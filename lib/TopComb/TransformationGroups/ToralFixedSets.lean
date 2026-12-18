module

public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.LocallySmoothFixed
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.Cech.ZeroConnected
public import TopComb.Cech.TorusDensity
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification

/-!
# Fixed sets of locally smooth actions of commutative groups

Facts used in the proof of Lemma IV.1.4 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 173, for a compact commutative Lie group `G`
acting locally smoothly on a Hausdorff space `M`. For a subgroup `K` of `G`, the fixed set `M^K`
is `MulAction.fixedPoints K M`.

* **Linear charts** (`exists_stabilizer_chart`): every `y ∈ M` has an open neighborhood `U` with a
  homeomorphism `f : U ≃ₜ ℝᵐ`, `f(y) = 0`, and a continuous orthogonal representation `ρ` of
  `G_y`, such that for every subgroup `K ⊆ G_y` the fixed set `M^K` corresponds in `U` to the
  linear subspace `chartFix ρ K` of vectors fixed by `K`. If `M` is a manifold modelled on `ℝⁿ`,
  then `m ≤ n` (invariance of dimension).
* **Fixed sets that agree near a point** (`fixedPoints_eq_of_eventually`): if `M^{K₁} ⊆ M^{K₂}`
  are both connected and they agree near a point of `M^{K₁}`, they are equal. The set of points of
  `M^{K₁}` near which the two sets agree is open; in a linear chart at a point of its closure the
  fixed sets are linear subspaces `V₁ ⊆ V₂`, and a linear subspace containing a neighborhood of
  one of its points in a larger subspace is that subspace, so the set is also closed in
  `M^{K₁}`. Bredon argues with invariance of domain.
* **Decreasing fixed sets** (`exists_fixedPoints_eq_of_monotone`): for an increasing sequence of
  subgroups with connected nonempty fixed sets, the fixed sets are eventually constant; in a
  linear chart at a point of `M^{K_j}`, each strict decrease before `j` lowers the dimension of
  the corresponding subspace (Bredon: "dim `F(K_i, M)` is eventually constant").
* **Smith theory** (`isModCohomologyDisk_fixedPoints_sup`): if `M^S` is mod `p` acyclic and
  finitistic and `P` is a finite `p`-group, then `M^{P ⊔ S} = (M^S)^P` is mod `p` acyclic
  (Theorem III.7.11, `Cech.fixed_isModCohomologyDisk`).
* **Tori** (`isModCohomologyDisk_fixedPoints_torus_sup`): if `M^S` is mod `q` acyclic for every
  prime `q` and `R` is a closed connected subgroup of `G` (a torus), then so is `M^{R ⊔ S}`: the
  subgroups of `R` of exponent `qᵐ` are finite `q`-groups whose union is dense in `R`
  (Lemma III.10.1, `Cech.dense_torus_orderOf_eq_prime_pow`), and their fixed sets decrease.
* **Isotropy groups near a point** (`exists_mem_nhds_finite_stabilizer`): only finitely many
  isotropy groups occur near a point (Proposition IV.1.2; for commutative `G`, orbit types are
  isotropy groups), and `eventually_le_stabilizer_of_lowerConverges`: for subgroups `P_i`
  accumulating at every point of a subgroup `R`, near `x` an isotropy group containing `P_i`
  contains `R` for all large `i`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction

open scoped Manifold ContDiff

namespace TopComb

universe u

/-! ### Fixed sets of subgroups -/

section Fixed

variable {G : Type*} [Group G] {M : Type*} [MulAction G M]

theorem mem_fixedPoints_subgroup_iff {K : Subgroup G} {x : M} :
    x ∈ fixedPoints K M ↔ K ≤ stabilizer G x :=
  ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.2⟩

theorem fixedPoints_subgroup_antitone {K L : Subgroup G} (h : K ≤ L) :
    fixedPoints L M ⊆ fixedPoints K M := fun _ hx =>
  mem_fixedPoints_subgroup_iff.2 (h.trans (mem_fixedPoints_subgroup_iff.1 hx))

theorem fixedPoints_subgroup_sup (K L : Subgroup G) :
    fixedPoints ↥(K ⊔ L) M = fixedPoints K M ∩ fixedPoints L M := by
  ext x
  simp only [mem_inter_iff, mem_fixedPoints_subgroup_iff, sup_le_iff]

theorem fixedPoints_subgroup_bot : fixedPoints ↥(⊥ : Subgroup G) M = univ :=
  eq_univ_of_forall fun _ => mem_fixedPoints_subgroup_iff.2 bot_le

variable [TopologicalSpace M] [T2Space M]

theorem isClosed_fixedPoints_subgroup [TopologicalSpace G] [ContinuousSMul G M]
    (K : Subgroup G) : IsClosed (fixedPoints K M) := by
  have : fixedPoints K M = ⋂ k : K, {x : M | (k : G) • x = x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h k => h k, fun h k => h k⟩
  rw [this]
  exact isClosed_iInter fun k => isClosed_eq (continuous_const_smul _) continuous_id

end Fixed

/-! ### Linear charts -/

section Chart

variable {G : Type*} [Group G] {M : Type*} [MulAction G M] {H : Subgroup G} {m : ℕ}

/-- **The subspace fixed by a subgroup** in a linear chart: for an orthogonal representation `ρ`
of a subgroup `H` of `G` and a subgroup `K` of `G`, the vectors fixed by `ρ(k)` for every
`k ∈ H ∩ K`. -/
def chartFix (ρ : H →* Matrix.orthogonalGroup (Fin m) ℝ) (K : Subgroup G) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {v | ∀ h : H, (h : G) ∈ K → orthogonalOp ρ h v = v}
  add_mem' ha hb h hh := by rw [map_add, ha h hh, hb h hh]
  zero_mem' h _ := map_zero _
  smul_mem' c v hv h hh := by rw [map_smul, hv h hh]

theorem mem_chartFix {ρ : H →* Matrix.orthogonalGroup (Fin m) ℝ} {K : Subgroup G}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ chartFix ρ K ↔ ∀ h : H, (h : G) ∈ K → orthogonalOp ρ h v = v :=
  Iff.rfl

theorem chartFix_antitone (ρ : H →* Matrix.orthogonalGroup (Fin m) ℝ) {K L : Subgroup G}
    (h : K ≤ L) : chartFix ρ L ≤ chartFix ρ K := fun _ hv k hk => hv k (h hk)

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [T2Space M]
  [ContinuousSMul G M]

/-- **Linear charts at a point** (Bredon, *Introduction to Compact Transformation Groups*,
p. 171): for a locally smooth action of a compact Lie group `G`, a point `y` has an open
neighborhood `U` with a homeomorphism `f : U ≃ₜ ℝᵐ`, `f(y) = 0`, carrying the action of `G_y`
to a continuous orthogonal representation `ρ`; for every subgroup `K ⊆ G_y`, a point `u ∈ U` is
fixed by `K` exactly when `f(u)` lies in the subspace `chartFix ρ K`. -/
theorem exists_stabilizer_chart (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (y : M) :
    ∃ (U : Set M) (m : ℕ) (ρ : stabilizer G y →* Matrix.orthogonalGroup (Fin m) ℝ)
      (f : U ≃ₜ EuclideanSpace ℝ (Fin m)), IsOpen U ∧ Continuous ρ ∧
      (∃ hy : y ∈ U, f ⟨y, hy⟩ = 0) ∧
      ∀ K : Subgroup G, K ≤ stabilizer G y → ∀ u : U,
        (u : M) ∈ fixedPoints K M ↔ f u ∈ chartFix ρ K := by
  have hcl : IsClosed (stabilizer G y : Set G) :=
    isClosed_stabilizer_of_continuousSMul (G := G) y
  have : CompactSpace (stabilizer G y) := isCompact_iff_compactSpace.mp hcl.isCompact
  have hMy := IsLocallySmooth.subgroup hG hM _ hcl
  obtain ⟨U, m, ρ, f, hU, hρ, hf, hy, -⟩ :=
    hMy.exists_fixedPoints_chart (x := y) fun g => g.2
  refine ⟨U, m, ρ, f, hU, hρ, hy, fun K hK u => ?_⟩
  have key : ∀ h : stabilizer G y, (h : G) • (u : M) = u ↔ orthogonalOp ρ h (f u) = f u := by
    intro h
    have h1 := hf h (f u)
    rw [f.symm_apply_apply] at h1
    change h • (u : M) = u ↔ _
    rw [← h1]
    constructor
    · intro h2
      apply f.symm.injective
      apply Subtype.ext
      rw [h2, f.symm_apply_apply]
    · intro h2
      rw [h2, f.symm_apply_apply]
  rw [mem_fixedPoints_subgroup_iff]
  constructor
  · intro hKu h hh
    exact (key h).1 (hKu hh)
  · intro hv k hk
    exact (key ⟨k, hK hk⟩).2 (hv _ hk)

omit [T2Space M] in
/-- **Dimension of linear charts.** On a manifold modelled on `ℝⁿ`, an open set homeomorphic to
`ℝᵐ` has `m ≤ n` (invariance of dimension). -/
theorem le_of_homeomorph_euclidean {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {U : Set M} (hU : IsOpen U) (f : U ≃ₜ EuclideanSpace ℝ (Fin m)) {y : M} (hy : y ∈ U) :
    m ≤ n := by
  let V : Set M := U ∩ (chartAt (EuclideanSpace ℝ (Fin n)) y).source
  have hV : IsOpen V := hU.inter (chartAt _ y).open_source
  have hyV : y ∈ V := ⟨hy, mem_chart_source _ y⟩
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  let g : V → EuclideanSpace ℝ (Fin m) := fun v => f ⟨v, v.2.1⟩
  have hg : IsOpenEmbedding g := by
    have hinc : IsOpenEmbedding (fun v : V => (⟨v, v.2.1⟩ : U)) :=
      (IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
        (hV.isOpenEmbedding_subtypeVal))
    exact f.isOpenEmbedding.comp hinc
  let c : V → EuclideanSpace ℝ (Fin n) := fun v => chartAt _ y v
  have hc : IsEmbedding c :=
    ((chartAt (EuclideanSpace ℝ (Fin n)) y).isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion inter_subset_right
        (hV.preimage continuous_subtype_val))).isEmbedding
  have := hg.finrank_le_of_isEmbedding hc
  simpa using this

end Chart

/-! ### Fixed sets agreeing near a point -/

section Agree

/-- A linear subspace `P ⊆ Q` which contains all points of `Q` near one of its points is `Q`. -/
theorem Submodule.eq_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : Submodule ℝ E} (hPQ : P ≤ Q) {v : E} (hv : v ∈ P)
    (h : ∀ᶠ w in 𝓝 v, w ∈ Q → w ∈ P) : P = Q := by
  refine le_antisymm hPQ fun q hq => ?_
  have ht : Tendsto (fun t : ℝ => v + t • q) (𝓝[≠] 0) (𝓝 v) := by
    have : Tendsto (fun t : ℝ => v + t • q) (𝓝 0) (𝓝 (v + (0 : ℝ) • q)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht0⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hP : v + t • q ∈ P := ht1 (Q.add_mem (hPQ hv) (Q.smul_mem t hq))
  have := P.sub_mem hP hv
  rw [add_sub_cancel_left] at this
  exact (P.smul_mem_iff ht0).1 this

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

/-- In a linear chart at `y ∈ M^{K₁} ⊆ M^{K₂}`, the fixed sets agree near `y` if and only if the
corresponding subspaces agree, and otherwise they agree near no point of `M^{K₁}` close to `y`. -/
theorem exists_nhds_fixedPoints_agree (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) {K₁ K₂ : Subgroup G}
    (h12 : fixedPoints K₁ M ⊆ fixedPoints K₂ M) {y : M} (hy : y ∈ fixedPoints K₁ M) :
    ∃ U ∈ 𝓝 y, (∀ z ∈ U, z ∈ fixedPoints K₂ M → z ∈ fixedPoints K₁ M) ∨
      ∀ z ∈ U, z ∈ fixedPoints K₁ M →
        ¬ ∀ᶠ z' in 𝓝 z, z' ∈ fixedPoints K₂ M → z' ∈ fixedPoints K₁ M := by
  obtain ⟨U, m, ρ, f, hU, -, ⟨hyU, -⟩, hf⟩ := exists_stabilizer_chart hG hM y
  have hK₁ : K₁ ≤ stabilizer G y := mem_fixedPoints_subgroup_iff.1 hy
  have hK₂ : K₂ ≤ stabilizer G y := mem_fixedPoints_subgroup_iff.1 (h12 hy)
  have hW : chartFix ρ K₁ ≤ chartFix ρ K₂ := fun v hv => by
    have h1 := (hf K₁ hK₁ (f.symm v)).2 (by rwa [f.apply_symm_apply])
    simpa using (hf K₂ hK₂ (f.symm v)).1 (h12 h1)
  refine ⟨U, hU.mem_nhds hyU, ?_⟩
  by_cases heq : chartFix ρ K₁ = chartFix ρ K₂
  · left
    intro z hz hz2
    have := (hf K₂ hK₂ ⟨z, hz⟩).1 hz2
    rw [← heq] at this
    exact (hf K₁ hK₁ ⟨z, hz⟩).2 this
  · right
    intro z hz hz1 hev
    refine heq (Submodule.eq_of_eventually hW ((hf K₁ hK₁ ⟨z, hz⟩).1 hz1) ?_)
    have hcont : Tendsto (fun w => (f.symm w : M)) (𝓝 (f ⟨z, hz⟩)) (𝓝 z) := by
      have := (continuous_subtype_val.comp f.symm.continuous).tendsto (f ⟨z, hz⟩)
      rwa [Function.comp_apply, f.symm_apply_apply] at this
    filter_upwards [hcont.eventually hev] with w hw hw2
    have h2 := (hf K₂ hK₂ (f.symm w)).2 (by rwa [f.apply_symm_apply])
    simpa using (hf K₁ hK₁ (f.symm w)).1 (hw h2)

/-- **Fixed sets that agree near a point are equal** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Lemma IV.1.4, p. 174: "these are both connected manifolds").
Let `M^{K₁} ⊆ M^{K₂}` be connected fixed sets of subgroups of a compact Lie group acting locally
smoothly on `M`. If they agree near a point of `M^{K₁}`, then they are equal. -/
theorem fixedPoints_eq_of_eventually (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) {K₁ K₂ : Subgroup G}
    (h12 : fixedPoints K₁ M ⊆ fixedPoints K₂ M) (hc₁ : IsPreconnected (fixedPoints K₁ M))
    (hc₂ : IsPreconnected (fixedPoints K₂ M)) {x : M} (hx : x ∈ fixedPoints K₁ M)
    (hloc : ∀ᶠ z in 𝓝 x, z ∈ fixedPoints K₂ M → z ∈ fixedPoints K₁ M) :
    fixedPoints K₁ M = fixedPoints K₂ M := by
  set A := fixedPoints K₁ M
  set B := fixedPoints K₂ M
  let O : Set M := {y | ∀ᶠ z in 𝓝 y, z ∈ B → z ∈ A}
  let O' : Set M := {y | ∀ᶠ z in 𝓝 y, z ∈ A → z ∉ O}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hO' : IsOpen O' := isOpen_setOfPred_eventually_nhds
  have hAO : A ⊆ O := by
    have hsub : A ⊆ O ∪ O' := by
      intro y hy
      by_cases hyO : y ∈ O
      · exact Or.inl hyO
      · right
        obtain ⟨U, hU, hU'⟩ := exists_nhds_fixedPoints_agree hG hM h12 hy
        rcases hU' with hU' | hU'
        · exact absurd (Filter.mem_of_superset hU fun z hz => hU' z hz) hyO
        · exact Filter.mem_of_superset hU fun z hz hzA hzO => hU' z hz hzA hzO
    rcases isPreconnected_iff_subset_of_disjoint.1 hc₁ O O' hO hO' hsub (by
      refine eq_empty_iff_forall_notMem.2 fun z ⟨hzA, hzO, hzO'⟩ => ?_
      exact hzO'.self_of_nhds hzA hzO) with h | h
    · exact h
    · exact absurd hloc ((h hx).self_of_nhds hx)
  refine le_antisymm h12 ?_
  have hAc : IsOpen Aᶜ := (isClosed_fixedPoints_subgroup K₁).isOpen_compl
  rcases isPreconnected_iff_subset_of_disjoint.1 hc₂ O Aᶜ hO hAc
    (fun z _ => (em (z ∈ A)).elim (fun h => Or.inl (hAO h)) Or.inr) (by
      refine eq_empty_iff_forall_notMem.2 fun z ⟨hzB, hzO, hzA⟩ => ?_
      exact hzA (hzO.self_of_nhds hzB)) with h | h
  · exact fun z hz => (h hz).self_of_nhds hz
  · exact absurd hx (h (h12 hx))

/-- **Decreasing fixed sets are eventually constant** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Lemma IV.1.4, p. 173). Let a compact Lie group act locally
smoothly on a manifold `M` modelled on `ℝⁿ`, and let `K₀ ⊆ K₁ ⊆ ⋯` be subgroups whose fixed sets
are connected and nonempty. Then the fixed sets `M^{K_j}` are eventually constant. -/
theorem exists_fixedPoints_eq_of_monotone (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (K : ℕ → Subgroup G) (hK : Monotone K) (hc : ∀ j, IsPreconnected (fixedPoints (K j) M))
    (hne : ∀ j, (fixedPoints (K j) M).Nonempty) :
    ∃ N, ∀ j ≥ N, fixedPoints (K j) M = fixedPoints (K N) M := by
  classical
  let D : Set ℕ := {l | fixedPoints (K (l + 1)) M ≠ fixedPoints (K l) M}
  have hbound : ∀ j, ((Finset.range j).filter (· ∈ D)).card ≤ n := by
    intro j
    obtain ⟨y, hy⟩ := hne j
    obtain ⟨U, m, ρ, f, hU, -, ⟨hyU, -⟩, hf⟩ := exists_stabilizer_chart hG hM y
    have hmn := le_of_homeomorph_euclidean (n := n) hU f hyU
    have hKy : ∀ l ≤ j, K l ≤ stabilizer G y := fun l hl =>
      (hK hl).trans (mem_fixedPoints_subgroup_iff.1 hy)
    let d : ℕ → ℕ := fun l => Module.finrank ℝ (chartFix ρ (K l))
    have hstep : ∀ l, l + 1 ≤ j → d (l + 1) + (if l ∈ D then 1 else 0) ≤ d l := by
      intro l hl
      have hle : chartFix ρ (K (l + 1)) ≤ chartFix ρ (K l) := chartFix_antitone ρ (hK l.le_succ)
      split_ifs with hD
      · have hlt : chartFix ρ (K (l + 1)) < chartFix ρ (K l) := by
          refine lt_of_le_of_ne hle fun heq => hD ?_
          refine fixedPoints_eq_of_eventually hG hM
            (fixedPoints_subgroup_antitone (hK l.le_succ)) (hc _) (hc _)
            (fixedPoints_subgroup_antitone (hK hl) hy) ?_
          filter_upwards [hU.mem_nhds hyU] with z hz hz2
          exact (hf _ (hKy _ hl) ⟨z, hz⟩).2
            (heq ▸ (hf _ (hKy l (by omega)) ⟨z, hz⟩).1 hz2)
        exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)
      · simpa using Submodule.finrank_mono hle
    have hind : ∀ l ≤ j, d l + ((Finset.range l).filter (· ∈ D)).card ≤ d 0 := by
      intro l
      induction l with
      | zero => intro _; simp
      | succ l ih =>
        intro hl
        have h1 := ih (by omega)
        have h2 := hstep l hl
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs at h2 ⊢ with hD
        · rw [Finset.card_insert_of_notMem (by simp)]
          omega
        · omega
    have h0 : d 0 ≤ m := (Submodule.finrank_le _).trans (by simp)
    have := hind j le_rfl
    omega
  have hfin : D.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have hsub : t ⊆ (Finset.range (t.sup id + 1)).filter (· ∈ D) := fun l hl =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)),
        ht hl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := hbound (t.sup id + 1)
    omega
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hjD : j ∉ D := fun h => by
      have := hN h
      omega
    simp only [D, mem_ofPred_eq, not_not] at hjD
    exact hjD.trans ih

end Agree

/-! ### Tori -/

section Torus

/-- **Compact connected commutative Lie groups are tori** (Theorem 0.5.4, TauCeti's
`TauCeti.nonempty_continuousMulEquiv_pi_circle`), for PaperLib's `IsFiniteDimRealLieGroup`. -/
theorem exists_continuousMulEquiv_pi_circle {K : Type*} [Group K] [TopologicalSpace K]
    [IsMulCommutative K] [CompactSpace K] [ConnectedSpace K]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) :
    ∃ d : ℕ, Nonempty (K ≃ₜ* (Fin d → Circle)) := by
  obtain ⟨_, d, cs, hL⟩ := hK
  let _ := cs
  have : LieGroup (𝓡 d) ∞ K := hL
  exact ⟨_, TauCeti.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d) (G := K)⟩

/-- The elements `z` of the circle with `zᴺ = 1`, `N > 0`, are finitely many. -/
theorem finite_setOf_pow_eq_one_circle {N : ℕ} (hN : 0 < N) :
    {z : Circle | z ^ N = 1}.Finite := by
  refine ((Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.preimage
    (Subtype.val_injective.injOn)).subset fun z hz => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_preimage, Polynomial.mem_nthRoots hN]
  have := congrArg (fun w : Circle => (w : ℂ)) (show z ^ N = 1 from hz)
  simpa using this

/-- The elements `g` of `Tᵈ` with `gᴺ = 1`, `N > 0`, are finitely many. -/
theorem finite_setOf_pow_eq_one_pi_circle {d N : ℕ} (hN : 0 < N) :
    {g : Fin d → Circle | g ^ N = 1}.Finite := by
  refine (Set.Finite.pi' fun _ => finite_setOf_pow_eq_one_circle hN).subset fun g hg i => ?_
  have := congrFun (show g ^ N = 1 from hg) i
  simpa using this

variable {G : Type*} [CommGroup G]

/-- The elements of a subgroup `R` of a commutative group with `gᴺ = 1`. -/
def torsionByIn (R : Subgroup G) (N : ℕ) : Subgroup G where
  carrier := {g | g ∈ R ∧ g ^ N = 1}
  mul_mem' ha hb := ⟨R.mul_mem ha.1 hb.1, by rw [mul_pow, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨R.one_mem, one_pow N⟩
  inv_mem' ha := ⟨R.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

theorem mem_torsionByIn {R : Subgroup G} {N : ℕ} {g : G} :
    g ∈ torsionByIn R N ↔ g ∈ R ∧ g ^ N = 1 :=
  Iff.rfl

theorem torsionByIn_le (R : Subgroup G) (N : ℕ) : torsionByIn R N ≤ R := fun _ h => h.1

theorem torsionByIn_mono (R : Subgroup G) {N N' : ℕ} (h : N ∣ N') :
    torsionByIn R N ≤ torsionByIn R N' := fun g hg => by
  obtain ⟨c, rfl⟩ := h
  exact ⟨hg.1, by rw [pow_mul, hg.2, one_pow]⟩

theorem isPGroup_torsionByIn (R : Subgroup G) {q : ℕ} (m : ℕ) :
    IsPGroup q (torsionByIn R (q ^ m)) := fun g =>
  ⟨m, Subtype.ext (by simpa using g.2.2)⟩

variable [TopologicalSpace G] [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M]

/-- **The fixed set of a subgroup** of a commutative group, as a `G`-invariant set. -/
def fixedPointsSubMulAction (S : Subgroup G) : SubMulAction G M where
  carrier := fixedPoints S M
  smul_mem' g x hx := mem_fixedPoints_subgroup_iff.2 fun s hs => by
    change s • g • x = g • x
    rw [smul_smul, mul_comm, ← smul_smul, (mem_fixedPoints_subgroup_iff.1 hx hs : s • x = x)]

omit [CompactSpace G] in
/-- **Smith theory for fixed sets of subgroups** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.7.11, p. 145). Let `S` and `P` be subgroups of a commutative group acting on
a paracompact Hausdorff space `M`, with `P` a finite `p`-group. If `M^S` is finitistic and mod `p`
acyclic, so is `M^{P ⊔ S} = (M^S)^P`. -/
theorem isModCohomologyDisk_fixedPoints_sup {p : ℕ} [Fact p.Prime] [ParacompactSpace M]
    (P S : Subgroup G) [Finite P] (hP : IsPGroup p P)
    (hS : Cech.IsModCohomologyDisk p (fixedPoints S M) ∅ 0)
    (hfin : Cech.Finitistic (fixedPoints S M)) :
    Cech.IsModCohomologyDisk p (fixedPoints ↥(P ⊔ S) M) ∅ 0 := by
  let Y := fixedPointsSubMulAction (G := G) (M := M) S
  have hYc : IsClosed (Y : Set M) := isClosed_fixedPoints_subgroup S
  have : ParacompactSpace Y := hYc.isClosedEmbedding_subtypeVal.paracompactSpace
  have : T2Space Y := inferInstanceAs (T2Space {x : M // x ∈ fixedPoints S M})
  have : ContinuousConstSMul P Y := ⟨fun c => continuous_induced_rng.2
    ((continuous_const_smul (c : G)).comp continuous_subtype_val)⟩
  have hT2 : T2Space Y := inferInstanceAs (T2Space {x : M // x ∈ fixedPoints S M})
  have h0 := @Cech.fixed_isModCohomologyDisk p _ P _ _ hP Y _ hT2 _ _ _ hfin ∅ isClosed_empty
    (fun _ => by simp) 0 hS
  obtain ⟨r, hr, hD, -⟩ := h0
  obtain rfl : r = 0 := Nat.le_zero.1 hr
  have hPY : ∀ z : fixedPoints P Y, (z : Y).1 ∈ fixedPoints P M := fun z c =>
    congrArg Subtype.val (z.2 c)
  have hw : ∀ w : fixedPoints ↥(P ⊔ S) M, (w : M) ∈ fixedPoints P M ∩ fixedPoints S M :=
    fun w => by rw [← fixedPoints_subgroup_sup]; exact w.2
  have hz : ∀ z : fixedPoints P Y, (z : Y).1 ∈ fixedPoints ↥(P ⊔ S) M := fun z => by
    rw [fixedPoints_subgroup_sup]; exact ⟨hPY z, (z : Y).2⟩
  let e : fixedPoints P Y ≃ₜ fixedPoints ↥(P ⊔ S) M :=
    { toFun z := ⟨(z : Y).1, hz z⟩
      invFun w := ⟨⟨w.1, (hw w).2⟩, fun c => Subtype.ext ((hw w).1 c)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hz
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact hD.of_homeomorph e (by simp)

/-- **Fixed sets of tori** (Bredon, *Introduction to Compact Transformation Groups*, proof of
Lemma IV.1.4, p. 173). Let a compact commutative Lie group `G` act locally smoothly on a
paracompact manifold `M` modelled on `ℝⁿ`, finitistic, and let `R` be a closed connected subgroup
of `G` (a torus). If `M^S` is mod `q` acyclic, then so is `M^{R ⊔ S}`: the subgroups `R_m` of
elements of `R` of order dividing `qᵐ` are finite `q`-groups with dense union in `R`, the fixed
sets `M^{R_m ⊔ S}` are mod `q` acyclic, hence connected, and they decrease, so they are eventually
equal to their intersection `M^{R ⊔ S}`. -/
theorem isModCohomologyDisk_fixedPoints_torus_sup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M] (hfin : Cech.Finitistic M)
    {R : Subgroup G} (hRc : IsClosed (R : Set G)) (hRconn : IsConnected (R : Set G))
    {S : Subgroup G} {q : ℕ} [hq : Fact q.Prime]
    (hS : Cech.IsModCohomologyDisk q (fixedPoints S M) ∅ 0) :
    Cech.IsModCohomologyDisk q (fixedPoints ↥(R ⊔ S) M) ∅ 0 := by
  have : CompactSpace R := isCompact_iff_compactSpace.mp hRc.isCompact
  have : ConnectedSpace R := isConnected_iff_connectedSpace.mp hRconn
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG R hRc)
  let K : ℕ → Subgroup G := fun m => torsionByIn R (q ^ m)
  have hKmono : Monotone K := fun m m' h => torsionByIn_mono R (pow_dvd_pow q h)
  have hKfin : ∀ m, Finite (K m) := fun m => by
    have hfin' := finite_setOf_pow_eq_one_pi_circle (d := d) (pow_pos hq.out.pos m)
    have : Finite {g : Fin d → Circle | g ^ q ^ m = 1} := hfin'.to_subtype
    refine Finite.of_injective (fun g : K m => (⟨e ⟨g, (mem_torsionByIn.1 g.2).1⟩, by
      change (e _) ^ q ^ m = 1
      rw [← map_pow, show (⟨g, (mem_torsionByIn.1 g.2).1⟩ : R) ^ q ^ m = 1 from
        Subtype.ext (mem_torsionByIn.1 g.2).2, map_one]⟩ :
        {g : Fin d → Circle | g ^ q ^ m = 1})) fun g g' h => ?_
    have := congrArg Subtype.val (e.injective (congrArg Subtype.val h))
    exact Subtype.ext this
  have hfS : Cech.Finitistic (fixedPoints S M) :=
    hfin.subtype_of_isClosed (isClosed_fixedPoints_subgroup S)
  have hF : ∀ m, Cech.IsModCohomologyDisk q (fixedPoints ↥(K m ⊔ S) M) ∅ 0 := fun m =>
    have := hKfin m
    isModCohomologyDisk_fixedPoints_sup (K m) S (isPGroup_torsionByIn R m) hS hfS
  obtain ⟨N, hN⟩ := exists_fixedPoints_eq_of_monotone (n := n) hG hM (fun m => K m ⊔ S)
    (fun m m' h => sup_le_sup_right (hKmono h) S)
    (fun m => by
      have := (hF m).connectedSpace
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance)
    (fun m => by
      have := (hF m).connectedSpace
      obtain ⟨x⟩ := (inferInstance : Nonempty (fixedPoints ↥(K m ⊔ S) M))
      exact ⟨x.1, x.2⟩)
  have heq : fixedPoints ↥(R ⊔ S) M = fixedPoints ↥(K N ⊔ S) M := by
    refine le_antisymm (fixedPoints_subgroup_antitone
      (sup_le_sup_right (torsionByIn_le R _) S)) fun x hx => ?_
    have hxm : ∀ m, K m ≤ stabilizer G x := fun m => by
      rcases le_total m N with h | h
      · exact (hKmono h).trans (le_sup_left.trans (mem_fixedPoints_subgroup_iff.1 hx))
      · exact le_sup_left.trans (mem_fixedPoints_subgroup_iff.1 ((hN m h).symm ▸ hx))
    rw [mem_fixedPoints_subgroup_iff, sup_le_iff] at hx ⊢
    refine ⟨fun r hr => ?_, hx.2⟩
    let C : Set R := Subtype.val ⁻¹' (stabilizer G x : Set G)
    have hC : IsClosed C :=
      (isClosed_stabilizer_of_continuousSMul (G := G) x).preimage continuous_subtype_val
    have hD : Dense (e.symm '' {z : Fin d → Circle | ∃ m : ℕ, orderOf z = q ^ m}) :=
      e.symm.surjective.denseRange.dense_image e.symm.continuous
        (Cech.dense_torus_orderOf_eq_prime_pow d hq.out)
    have hDC : e.symm '' {z : Fin d → Circle | ∃ m : ℕ, orderOf z = q ^ m} ⊆ C := by
      rintro _ ⟨z, ⟨m, hm⟩, rfl⟩
      refine hxm m ⟨(e.symm z).2, ?_⟩
      have h1 : orderOf (e.symm z) = q ^ m :=
        (MulEquiv.orderOf_eq e.toMulEquiv.symm z).trans hm
      have h2 := pow_orderOf_eq_one (e.symm z)
      rw [h1] at h2
      exact congrArg Subtype.val h2
    have := (closure_minimal hDC hC)
    rw [hD.closure_eq] at this
    exact this (mem_univ ⟨r, hr⟩)
  rw [heq]
  exact hF N

end Torus

/-! ### Isotropy groups near a point -/

section Isotropy

open scoped Pointwise

/-- **Lower convergence of subgroups**: every neighborhood of every point of `L` meets `P i` for
all large `i`. For `L = G` this is the convergence `P i → G` of Lemma IV.1.4 of Bredon,
*Introduction to Compact Transformation Groups* (p. 173), in metric-free form. -/
def LowerConverges {G : Type*} [Group G] [TopologicalSpace G] (P : ℕ → Subgroup G)
    (L : Set G) : Prop :=
  ∀ g ∈ L, ∀ W ∈ 𝓝 g, ∀ᶠ i in atTop, ((P i : Set G) ∩ W).Nonempty

section LowerConverges

variable {G : Type*} [Group G] [TopologicalSpace G] {P P' : ℕ → Subgroup G} {L L' : Set G}

theorem LowerConverges.mono_right (h : LowerConverges P L) (hL : L' ⊆ L) :
    LowerConverges P L' := fun g hg => h g (hL hg)

theorem LowerConverges.mono_left (h : LowerConverges P L) (hP : ∀ i, P i ≤ P' i) :
    LowerConverges P' L := fun g hg W hW =>
  (h g hg W hW).mono fun _ hi => hi.mono (inter_subset_inter_left _ (hP _))

theorem LowerConverges.comp (h : LowerConverges P L) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LowerConverges (P ∘ φ) L := fun g hg W hW =>
  hφ.tendsto_atTop.eventually (h g hg W hW)

end LowerConverges

/-- In a commutative group, conjugate subgroups are equal. -/
theorem Subgroup.eq_of_isConjugate {G : Type*} [CommGroup G] {H₁ H₂ : Subgroup G}
    (h : H₁.IsConjugate H₂) : H₁ = H₂ := by
  obtain ⟨g, hg⟩ := h
  have : MulAut.conj g = 1 := MulEquiv.ext fun x => by simp [mul_comm g x]
  rw [this, one_smul] at hg
  exact hg

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

/-- **Finitely many isotropy groups near a point** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition IV.1.2, p. 173): for a locally smooth action of a compact
commutative Lie group, only finitely many isotropy groups occur near each point. -/
theorem exists_mem_nhds_finite_stabilizer (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (x : M) :
    ∃ U ∈ 𝓝 x, ((fun y => stabilizer G y) '' U).Finite := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := hM x
  refine ⟨(univ : Set G) • S, (hS.1.isOpen_smul isOpen_univ).mem_nhds
    ⟨1, mem_univ _, x, hS.1.mem, one_smul _ _⟩, ?_⟩
  refine Set.Finite.of_finite_image (f := OrbitType.mk) ?_ fun H₁ _ H₂ _ h =>
    Subgroup.eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 h)
  rw [image_image]
  exact hS.finite_image_orbitTypeOf hG

/-- **Isotropy groups near a point and lower limits** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Lemma IV.1.4, p. 174). If the subgroups `P i` accumulate at
every point of `R`, then near `x`, for all large `i`, every isotropy group containing `P i`
contains `R`. -/
theorem eventually_le_stabilizer_of_lowerConverges
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    {P : ℕ → Subgroup G} {R : Subgroup G} (hP : LowerConverges P R) (x : M) :
    ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ U, P i ≤ stabilizer G y → R ≤ stabilizer G y := by
  obtain ⟨U, hU, hfin⟩ := exists_mem_nhds_finite_stabilizer hG hM x
  refine ⟨U, hU, ?_⟩
  have hev : ∀ L ∈ ((fun y => stabilizer G y) '' U) ∩ {L | ¬ R ≤ L},
      ∀ᶠ i in atTop, ¬ P i ≤ L := by
    rintro _ ⟨⟨y, -, rfl⟩, hR⟩
    obtain ⟨r, hr, hry⟩ := IsConcreteLE.not_le_iff_exists.1 hR
    have hW : ((stabilizer G y : Set G))ᶜ ∈ 𝓝 r :=
      (isClosed_stabilizer_of_continuousSMul (G := G) y).isOpen_compl.mem_nhds hry
    filter_upwards [hP r hr _ hW] with i ⟨g, hgP, hgW⟩ hPL
    exact hgW (hPL hgP)
  filter_upwards [(eventually_all_finite (hfin.inter_of_left _)).2 hev] with i hi y hy hPy
  by_contra hR
  exact hi _ ⟨⟨y, hy, rfl⟩, hR⟩ hPy

end Isotropy

end TopComb
