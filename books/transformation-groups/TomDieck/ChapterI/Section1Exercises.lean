module

public import TomDieck.ChapterI.Section1
public import TopComb.TransformationGroups.BasicExamples.IntegerCharacterTopologies
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Order.Extension.Well
public import TauCeti.Topology.Algebra.Group.Subgroup
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Chapter I, Section 1: exercises

The exercises (1.25) of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 8–9). Exercise 3
asks for the proofs of (1.6), (1.11), (1.12) and (1.15), which are `proposition_I_1_6`,
`display_I_1_11`, `display_I_1_12` and `proposition_I_1_15`, and Exercise 14 is
`exercise_I_1_25_14`, all in `TomDieck.ChapterI.Section1`.

The orbit space `K\G` is `MulAction.orbitRel.Quotient K G`, for the left multiplication of the
subgroup `K` on `G`, and the right action of `H` on `K\G` is the action of the opposite group
`H.op`. For subsets `V ⊆ G`, `Vⁿ` is the pointwise power, the set of the products `g₁ ⋯ gₙ` with
`gᵢ ∈ V`.
-/

@[expose] public section

open Set Topology MulAction Pointwise

namespace TomDieck

section Cosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Exercise I.(1.25).1** (p. 8), first part. For a subgroup `H` of a topological group `G`, the
map `q : G → G/H` is open, `id × q : G × G → G × G/H` is a quotient map, and the action (1.4) of
`G` on `G/H` is continuous. -/
theorem exercise_I_1_25_1 (H : Subgroup G) :
    IsOpenMap (QuotientGroup.mk : G → G ⧸ H) ∧
      IsQuotientMap (Prod.map id QuotientGroup.mk : G × G → G × (G ⧸ H)) ∧
      ContinuousSMul G (G ⧸ H) :=
  ⟨QuotientGroup.isOpenMap_coe,
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap, inferInstance⟩

omit [IsTopologicalGroup G] in
/-- **Exercise I.(1.25).1** (p. 8), second part. For subgroups `H` and `K` of `G`, the orbit spaces
`K\(G/H)` and `(K\G)/H` are homeomorphic; the class of `g` corresponds to the class of `g`. -/
theorem exercise_I_1_25_1_double (H K : Subgroup G) :
    letI := TopComb.commutingQuotientMulAction K G H.op
    ∃ e : orbitRel.Quotient K (G ⧸ H) ≃ₜ orbitRel.Quotient H.op (orbitRel.Quotient K G),
      ∀ g : G, e (Quotient.mk _ (g : G ⧸ H)) = Quotient.mk _ (Quotient.mk _ g) :=
  letI := TopComb.commutingQuotientMulAction K G H.op
  letI := TopComb.commutingQuotientMulAction H.op G K
  ⟨(TopComb.commutingQuotientHomeomorph H.op G K), fun _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Exercise I.(1.25).2** (p. 8). For the action of `G` on its subgroups by conjugation, the
isotropy group at `H` is the normalizer `N H = {g | g H g⁻¹ = H}`. -/
theorem exercise_I_1_25_2 (H : Subgroup G) (g : G) :
    (ConjAct.toConjAct g ∈ stabilizer (ConjAct G) H ↔ g ∈ Subgroup.normalizer (H : Set G)) ∧
      (g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = H) := by
  have h : ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := rfl
  have h' : g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = H := by
    rw [Subgroup.mem_normalizer_iff'', SetLike.ext_iff]
    refine ⟨fun hg x => ?_, fun hg x => ?_⟩
    · rw [Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hg]
        simpa [mul_assoc] using hy
      · intro hx
        exact ⟨g⁻¹ * x * g, (hg x).1 hx, by simp [mul_assoc]⟩
    · rw [← hg x, Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [mul_assoc] using hy
      · intro hx
        exact ⟨_, hx, by simp [mul_assoc]⟩
  exact ⟨by rw [mem_stabilizer_iff, h, h'], h'⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Exercise I.(1.25).4** (p. 8). The isotropy group of the `G`-space `G/H` at `g H` is
`g H g⁻¹`. -/
theorem exercise_I_1_25_4 (H : Subgroup G) (g : G) :
    stabilizer G (g : G ⧸ H) = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_stabilizer_iff, MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, Subgroup.mem_map]
  constructor
  · exact fun hx => ⟨_, hx, by simp [mul_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Exercise I.(1.25).5** (p. 8). The kernel of the action of `G` on `G/H` is the intersection
`⋂ g H g⁻¹` of the conjugates of `H`, the largest normal subgroup of `G` contained in `H`; so the
action is effective if and only if this intersection is trivial, that is, if and only if `H`
contains no normal subgroup of `G` except `{e}`. -/
theorem exercise_I_1_25_5 (H : Subgroup G) :
    (∀ g : G, (∀ x : G ⧸ H, g • x = x) ↔ ∀ a : G, a * g * a⁻¹ ∈ H) ∧
      (FaithfulSMul G (G ⧸ H) ↔ ∀ g : G, (∀ a : G, a * g * a⁻¹ ∈ H) → g = 1) ∧
      (FaithfulSMul G (G ⧸ H) ↔ ∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥) := by
  have h1 (g : G) : (∀ x : G ⧸ H, g • x = x) ↔ ∀ a : G, a * g * a⁻¹ ∈ H := by
    change _ ↔ g ∈ H.normalCore
    rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker, Equiv.ext_iff]
    rfl
  have h2 : FaithfulSMul G (G ⧸ H) ↔ ∀ g : G, (∀ a : G, a * g * a⁻¹ ∈ H) → g = 1 := by
    refine ⟨fun _ g hg => eq_of_smul_eq_smul (α := G ⧸ H) fun x => ?_,
      fun h => ⟨fun {a b} hab => ?_⟩⟩
    · rw [(h1 g).2 hg x, one_smul]
    · refine (inv_mul_eq_one.1 (h (a⁻¹ * b) ((h1 _).1 fun x => ?_)))
      rw [mul_smul, ← hab x, inv_smul_smul]
  refine ⟨h1, h2, h2.trans ⟨fun h N hN hNH => ?_, fun h g hg => ?_⟩⟩
  · exact (Subgroup.eq_bot_iff_forall N).2 fun g hg => h g fun a => hNH (hN.conj_mem g hg a)
  · have := h H.normalCore H.normalCore_normal H.normalCore_le
    exact (Subgroup.eq_bot_iff_forall _).1 this g hg

end Cosets

section TopologicalGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Exercise I.(1.25).6** (pp. 8–9). The closure of a subgroup `H` of a topological group `G` is
a subgroup; it is normal if `H` is normal, and commutative if `H` is commutative and `G` is a
Hausdorff space. The connected component `G₀` of `e` is a closed normal subgroup. -/
theorem exercise_I_1_25_6 (H : Subgroup G) :
    (∃ K : Subgroup G, (K : Set G) = closure H ∧ (H.Normal → K.Normal) ∧
        (T2Space G → (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)) ∧
      ∃ G₀ : Subgroup G, (G₀ : Set G) = connectedComponent 1 ∧ IsClosed (G₀ : Set G) ∧
        G₀.Normal := by
  refine ⟨⟨H.topologicalClosure, rfl, fun _ => H.is_normal_topologicalClosure,
    fun _ h x hx y hy => ?_⟩, ⟨Subgroup.connectedComponentOfOne G, rfl,
      isClosed_connectedComponent, ⟨fun n hn g => ?_⟩⟩⟩
  · have : IsMulCommutative H := ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩
    exact congrArg Subtype.val
      (IsMulCommutative.is_comm.comm (⟨x, hx⟩ : H.topologicalClosure) ⟨y, hy⟩)
  · have h := (IsTopologicalGroup.continuous_conj g).image_connectedComponent_subset (1 : G)
    have h' := h (mem_image_of_mem _ hn)
    simpa using h'

/-- **Exercise I.(1.25).6** (p. 9), the question whether the Hausdorff property is needed. There
are a topological group which is not a Hausdorff space and a commutative subgroup whose closure is
not commutative: the trivial subgroup of the group `S₃` with the indiscrete topology. -/
theorem exercise_I_1_25_6_hausdorff :
    ∃ _ : TopologicalSpace (Equiv.Perm (Fin 3)), IsTopologicalGroup (Equiv.Perm (Fin 3)) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 3)), (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
        ∃ x ∈ closure (H : Set (Equiv.Perm (Fin 3))),
          ∃ y ∈ closure (H : Set (Equiv.Perm (Fin 3))), x * y ≠ y * x := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊤
  have : IndiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  refine ⟨⊤, ⟨⟩, ⊥, ?_, ?_⟩
  · intro x hx y hy
    rw [Subgroup.mem_bot] at hx hy
    rw [hx, hy]
  · have h : closure ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) = univ :=
      closure_indiscrete ⟨1, Subgroup.mem_bot.2 rfl⟩
    rw [h]
    exact ⟨Equiv.swap 0 1, mem_univ _, Equiv.swap 1 2, mem_univ _, by decide⟩

/-- **Exercise I.(1.25).7** (p. 9). If `H` is closed in `G`, then the normalizer
`N H = {g | g H g⁻¹ = H}` is closed in `G`. -/
theorem exercise_I_1_25_7 (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsClosed (Subgroup.normalizer (H : Set G) : Set G) :=
  Subgroup.isClosed_normalizer hH

/-- **Exercise I.(1.25).8** (p. 9). Let `G` be connected and let `V` be a neighbourhood of `e`.
Then `G = ⋃_{n ≥ 1} Vⁿ`. -/
theorem exercise_I_1_25_8 [ConnectedSpace G] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ⋃ (n : ℕ) (_ : 1 ≤ n), V ^ n = univ := by
  -- the powers of `W = V ∩ V⁻¹` form an open subgroup
  let W : Set G := V ∩ V⁻¹
  have hW : W ∈ 𝓝 (1 : G) := Filter.inter_mem hV (inv_mem_nhds_one G hV)
  have hWinv : W⁻¹ = W := by simp [W, inter_comm]
  let H : Subgroup G :=
    { carrier := {g | ∃ n : ℕ, 1 ≤ n ∧ g ∈ W ^ n}
      one_mem' := ⟨1, le_rfl, by simpa using mem_of_mem_nhds hW⟩
      mul_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
        exact ⟨n + m, by omega, by rw [pow_add]; exact mul_mem_mul ha hb⟩
      inv_mem' := by
        rintro a ⟨n, hn, ha⟩
        refine ⟨n, hn, ?_⟩
        rw [← hWinv, inv_pow]
        exact inv_mem_inv.2 ha }
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (Filter.mem_of_superset hW fun g hg => ⟨1, le_rfl, by simpa using hg⟩)
  have huniv : (H : Set G) = univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, H.one_mem⟩
  refine eq_univ_of_forall fun g => ?_
  obtain ⟨n, hn, hg⟩ : g ∈ (H : Set G) := huniv ▸ mem_univ g
  exact mem_iUnion₂.2 ⟨n, hn, pow_subset_pow_left inter_subset_left hg⟩

/-- **Exercise I.(1.25).9** (p. 9). An open subgroup of `G` is closed in `G`. -/
theorem exercise_I_1_25_9 (H : Subgroup G) (hH : IsOpen (H : Set G)) : IsClosed (H : Set G) :=
  H.isClosed_of_isOpen hH

omit [IsTopologicalGroup G] in
/-- **Exercise I.(1.25).10** (p. 9). Let `U` be a neighbourhood of `e`. There is a neighbourhood
`V` of `e` with `V = V⁻¹` and `V² ⊆ U`, and `closure V ⊆ U` for each such `V`. If `G` is a
`T₀`-space, then `G` is regular and a Hausdorff space. -/
theorem exercise_I_1_25_10 [IsTopologicalGroup G] :
    (∀ U ∈ 𝓝 (1 : G), (∃ V ∈ 𝓝 (1 : G), V⁻¹ = V ∧ V ^ 2 ⊆ U) ∧
        ∀ V ∈ 𝓝 (1 : G), V⁻¹ = V → V ^ 2 ⊆ U → closure V ⊆ U) ∧
      (T0Space G → RegularSpace G ∧ T2Space G) := by
  refine ⟨fun U hU => ⟨?_, fun V hV hVs hVU x hx => ?_⟩, fun _ => ⟨inferInstance, inferInstance⟩⟩
  · obtain ⟨W, hW, hWU⟩ := exists_nhds_one_split hU
    refine ⟨W ∩ W⁻¹, Filter.inter_mem hW (inv_mem_nhds_one G hW), by simp [inter_comm], ?_⟩
    rw [sq]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hWU a ha.1 b hb.1
  · have h : (fun y : G => y⁻¹ * x) ⁻¹' V ∈ 𝓝 x :=
      (by fun_prop : Continuous fun y : G => y⁻¹ * x).continuousAt (by simpa using hV)
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff_nhds.1 hx _ h
    refine hVU ?_
    rw [sq]
    exact ⟨y, hyV, _, hy, by simp⟩

/-- **Exercise I.(1.25).11** (p. 9). Let `H` be a subgroup of `G` and `U` a neighbourhood of `e`.
If `closure U ∩ H` is closed in `G`, then `H` is closed in `G`. -/
theorem exercise_I_1_25_11 (H : Subgroup G) {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : IsClosed (closure U ∩ H)) : IsClosed (H : Set G) := by
  refine H.isClosed_of_isLocallyClosedAt H.one_mem ?_
  have h5 : ∃ Z, IsClosed Z ∧ (H : Set G) =ᶠ[𝓝 1] Z := by
    refine ⟨_, h, ?_⟩
    filter_upwards [hU] with x hx
    exact ⟨fun hxH => ⟨subset_closure hx, hxH⟩, fun hxH => hxH.2⟩
  exact ((isLocallyClosedAt_tfae (H : Set G) 1).out 1 5).2 h5

/-- **Exercise I.(1.25).12** (p. 9). Let `G` be a `T₀`-group and let `H` be a subgroup which is
locally compact in the induced topology. Then `H` is closed in `G`. -/
theorem exercise_I_1_25_12 [T0Space G] (H : Subgroup G) [LocallyCompactSpace H] :
    IsClosed (H : Set G) := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  rw [nhds_subtype_eq_comap] at hK1
  obtain ⟨O, hO, hOK⟩ := hK1
  obtain ⟨V, hV, hVc, hVO⟩ := exists_mem_nhds_isClosed_subset hO
  refine exercise_I_1_25_11 H hV ?_
  have hKc : IsClosed (((↑) : H → G) '' K) := (hK.image continuous_subtype_val).isClosed
  convert hVc.inter hKc using 1
  rw [hVc.closure_eq]
  ext x
  refine ⟨fun ⟨hx, hxH⟩ => ⟨hx, ⟨x, hxH⟩, hOK (hVO hx), rfl⟩, ?_⟩
  rintro ⟨hx, y, -, rfl⟩
  exact ⟨hx, y.2⟩

end TopologicalGroups

/-- **Exercise I.(1.25).13** (p. 9). For `c ∈ ℝ` let `𝒪(c)` be the coarsest topology on `ℤ` for
which `f_c : ℤ → ℂ`, `n ↦ exp(2 π i c n)`, is continuous. Then `(ℤ, 𝒪(c))` is a topological group.
The topologies `𝒪(c)` and `𝒪(d)` are equal if and only if `ℤ c + ℤ = ℤ d + ℤ`; for irrational `c`
this means that `d - c` or `d + c` is an integer, and for rational `c`, `d` that `c` and `d` have
the same denominator (in lowest terms). -/
theorem exercise_I_1_25_13 :
    (∀ c : ℝ, @IsTopologicalAddGroup ℤ (TopComb.integerCharacterTopology c) _) ∧
      (∀ c d : ℝ, TopComb.integerCharacterTopology c = TopComb.integerCharacterTopology d ↔
        (∃ a b : ℤ, d = a * c + b) ∧ ∃ a b : ℤ, c = a * d + b) ∧
      (∀ c d : ℝ, Irrational c →
        (TopComb.integerCharacterTopology c = TopComb.integerCharacterTopology d ↔
          ∃ b : ℤ, d = c + b ∨ d = -c + b)) ∧
      ∀ c d : ℚ, TopComb.integerCharacterTopology c = TopComb.integerCharacterTopology d ↔
        c.den = d.den :=
  ⟨fun c => by
      rw [TopComb.integerCharacterTopology_eq]
      exact TopComb.isTopologicalAddGroup_zpowTopology _,
    fun _ _ => TopComb.integerCharacterTopology_eq_iff,
    fun _ _ => TopComb.integerCharacterTopology_eq_iff_of_irrational,
    fun _ _ => TopComb.integerCharacterTopology_eq_iff_of_rat⟩

/-- **Exercise I.(1.25).13** (p. 9), the last part. With the coarsest topology for which all the
functions `f_c`, `c ∈ ℝ`, are continuous, `ℤ` is a topological group without a countable base for
its topology; it has no countable neighbourhood base at `0` either. -/
theorem exercise_I_1_25_13_uncountable :
    ∃ τ : TopologicalSpace ℤ, τ = ⨅ c : ℝ, TopComb.integerCharacterTopology c ∧
      @IsTopologicalAddGroup ℤ τ _ ∧ ¬ @SecondCountableTopology ℤ τ ∧
      ¬ @FirstCountableTopology ℤ τ :=
  ⟨TopComb.integerBohrTopology, rfl, TopComb.isTopologicalAddGroup_integerBohrTopology,
    fun h => TopComb.not_firstCountableTopology_integerBohrTopology (by
      let := TopComb.integerBohrTopology; infer_instance),
    TopComb.not_firstCountableTopology_integerBohrTopology⟩

section Chains

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Exercise I.(1.25).15** (p. 9), the chain condition. If `H₁ ⊇ H₂ ⊇ H₃ ⊇ ⋯` is a sequence of
closed subgroups of a compact Lie group `G`, then there is a `k` with `H_n = H_k` for `n > k`. -/
theorem exercise_I_1_25_15 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : ℕ → Subgroup G) (hc : ∀ n, IsClosed (H n : Set G)) (hH : ∀ n, H (n + 1) ≤ H n) :
    ∃ k, ∀ n > k, H n = H k := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    (TopComb.wellFounded_isClosed_lt hG).has_min (range H) ⟨_, mem_range_self 0⟩
  refine ⟨k, fun n hn => ?_⟩
  have h : H n ≤ H k := antitone_nat_of_succ_le hH hn.le
  by_contra hne
  exact hk (H n) (mem_range_self n) ⟨hc n, lt_of_le_of_ne h hne⟩

/-- **Exercise I.(1.25).15** (p. 9), second part. Subconjugacy is a partial order on the set of
conjugacy classes of closed subgroups of a compact Lie group `G`, and it can be refined to a
well-ordering. The conjugacy classes are the elements of `OrbitType G`, and the classes of closed
subgroups are those with a closed representative; `(H) ≤ (K)` means that a conjugate of `H` is
contained in `K`. -/
theorem exercise_I_1_25_15_wellOrder (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (∀ o p : {o : OrbitType G // IsClosed (o.out : Set G)}, o ≤ p → p ≤ o → o = p) ∧
    ∃ s : {o : OrbitType G // IsClosed (o.out : Set G)} →
        {o : OrbitType G // IsClosed (o.out : Set G)} → Prop,
      IsWellOrder _ s ∧ ∀ o p, o ≤ p → o ≠ p → s o p := by
  have := hG.isTopologicalGroup
  let r : {o : OrbitType G // IsClosed (o.out : Set G)} →
      {o : OrbitType G // IsClosed (o.out : Set G)} → Prop := fun o p => o ≤ p ∧ o ≠ p
  have hcl : ∀ {H : Subgroup G}, IsClosed (H : Set G) → ∀ g : G,
      IsClosed ((MulAut.conj g • H : Subgroup G) : Set G) := by
    intro H hH g
    have : ((MulAut.conj g • H : Subgroup G) : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' H := by
      ext x
      rw [SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
        MulAut.smul_def, MulAut.conj_apply, inv_inv]
      rfl
    rw [this]
    exact hH.preimage (by fun_prop)
  have hr : WellFounded r := by
    refine WellFounded.wellFounded_iff_has_min.2 fun S ⟨o, ho⟩ => ?_
    obtain ⟨H, ⟨p, hp, hpH, hH⟩, hmin⟩ := (TopComb.wellFounded_isClosed_lt hG).has_min
      {H | ∃ p ∈ S, OrbitType.mk H = p.1 ∧ IsClosed (H : Set G)} ⟨_, o, ho, Quotient.out_eq _, o.2⟩
    refine ⟨p, hp, fun q hq ⟨hqp, hne⟩ => ?_⟩
    have hqp' : OrbitType.mk q.1.out ≤ OrbitType.mk H := by
      rw [hpH, OrbitType.mk_out]; exact hqp
    obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.1 hqp'
    have hmk : OrbitType.mk (MulAut.conj g • q.1.out) = q.1 := by
      rw [OrbitType.mk_conj_smul, OrbitType.mk_out]
    refine hmin _ ⟨q, hq, hmk, hcl q.2 g⟩ ⟨hcl q.2 g, lt_of_le_of_ne hg fun h => hne ?_⟩
    exact Subtype.ext (by rw [← hmk, h, hpH])
  have : WellFounded r := hr
  refine ⟨fun o p hop hpo => ?_, ?_⟩
  · by_contra hne
    exact hr.asymmetric (a := o) (b := p) ⟨hop, hne⟩ ⟨hpo, Ne.symm hne⟩
  · obtain ⟨s, hs, hsw⟩ := WellFounded.exists_well_order_ge r
    exact ⟨s, hsw, fun o p h h' => hs _ _ ⟨h, h'⟩⟩

end Chains

end TomDieck
