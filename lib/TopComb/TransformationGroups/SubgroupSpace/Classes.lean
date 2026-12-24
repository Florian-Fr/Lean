module

public import TopComb.TransformationGroups.SubgroupSpace.Basic
public import TopComb.TransformationGroups.ToralSubgroups
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The space of conjugacy classes of closed subgroups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.3, p. 249. For a compact
group `G` the space `ψ(G) = S(G)/G` of conjugacy classes `(H)` of closed subgroups is the orbit
space of the conjugation action on the space `S(G)` (`SubgroupSpace G`), and `φ(G) ⊆ ψ(G)`
consists of the classes `(H)` with finite `WH = NH/H`.

* `SubgroupClassSpace G`: the space `ψ(G)`, compact and Hausdorff for compact Hausdorff `G`, and
  metrizable if `G` is second countable;
* `SubgroupClassSpace.toOrbitType`: the inclusion of `ψ(G)` in the set `OrbitType G` of conjugacy
  classes of all subgroups, which defines the relation `(H) ≤ (K)`;
* `finiteWeylClasses G`: the subset `φ(G)`;
* `SubgroupSpace.eventually_exists_smul_le`: the closed subgroups near `H` in `S(G)` are conjugate
  into `H` by elements near `1`, for a compact Lie group (from the theorem of Montgomery and
  Zippin, `SubconjugateNear`);
* `SubgroupClassSpace.exists_tendsto_le` (Proposition (3.3)): if `(H_i) → (H)` in `ψ(G)`, there
  are `K_i ⊆ H` with `(K_i) = (H_i)` for large `i` and `K_i → H`;
* `countable_subgroupClassSpace`: for a compact Lie group `ψ(G)` is countable; hence it is
  totally disconnected;
* `isClosed_finiteWeylClasses`: for a compact Lie group `φ(G)` is closed in `ψ(G)`.

The countability is proved by induction over the closed subgroups `H` of `G`, for the set of
classes `(K)` with `K ⊆ H`. The proper closed subgroups of `H` form a second countable space, and
those near `K` are conjugate to subgroups of `K`; hence countably many proper closed subgroups
`K_j ⊂ H` suffice for every proper closed subgroup of `H` to be conjugate to a subgroup of some
`K_j`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Pointwise TopologicalSpace Manifold

open scoped ContDiff

namespace TopComb

/-! ### The space `ψ(G)` -/

/-- **The space `ψ(G) = S(G)/G`** of conjugacy classes of closed subgroups (tom Dieck,
*Transformation Groups*, Proposition IV.(3.2) (p. 249)). -/
def SubgroupClassSpace (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Type _ :=
  orbitRel.Quotient G (SubgroupSpace G)

namespace SubgroupClassSpace

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The conjugacy class `(H) ∈ ψ(G)` of a closed subgroup `H`. -/
def mk (H : SubgroupSpace G) : SubgroupClassSpace G := Quotient.mk (orbitRel G _) H

theorem mk_surjective : Function.Surjective (mk (G := G)) := Quotient.mk_surjective

@[elab_as_elim]
theorem ind {p : SubgroupClassSpace G → Prop} (h : ∀ H, p (mk H)) (c : SubgroupClassSpace G) :
    p c :=
  Quotient.ind h c

theorem mk_eq_mk_iff {H K : SubgroupSpace G} : mk H = mk K ↔ ∃ g : G, g • K = H :=
  Quotient.eq.trans orbitRel_apply

@[simp]
theorem mk_smul (g : G) (H : SubgroupSpace G) : mk (g • H) = mk H := mk_eq_mk_iff.2 ⟨g, rfl⟩

/-- The conjugacy class of a closed subgroup as an orbit type. -/
def toOrbitType (c : SubgroupClassSpace G) : OrbitType G :=
  Quotient.liftOn c (fun H => OrbitType.mk H.toSubgroup) fun H K h => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 h
    exact (orbitType_mk_eq_mk_iff.2 ⟨g, congrArg SubgroupSpace.toSubgroup hg⟩).symm

@[simp]
theorem toOrbitType_mk (H : SubgroupSpace G) : (mk H).toOrbitType = OrbitType.mk H.toSubgroup :=
  rfl

theorem toOrbitType_injective : Function.Injective (toOrbitType (G := G)) := by
  intro c d h
  induction c using ind with | h H => ?_
  induction d using ind with | h K => ?_
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h.symm
  exact mk_eq_mk_iff.2 ⟨g, SubgroupSpace.toSubgroup_injective hg⟩

/-- `(H) ≤ (K)`: a subgroup conjugate to `H` is contained in `K`. -/
theorem toOrbitType_mk_le_mk_iff {H K : SubgroupSpace G} :
    (mk H).toOrbitType ≤ (mk K).toOrbitType ↔ ∃ g : G, g • H ≤ K :=
  orbitType_mk_le_mk_iff

end Basic

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

instance : TopologicalSpace (SubgroupClassSpace G) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient G (SubgroupSpace G)))

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (G := G)) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem continuous_mk : Continuous (mk (G := G)) := isOpenQuotientMap_mk.continuous

/-- `ψ(G)` is compact. -/
instance [T2Space G] : CompactSpace (SubgroupClassSpace G) :=
  inferInstanceAs (CompactSpace (Quotient (orbitRel G (SubgroupSpace G))))

/-- `ψ(G)` is Hausdorff. -/
instance [T2Space G] : T2Space (SubgroupClassSpace G) :=
  t2Space_orbitRel_quotient (G := G) (X := SubgroupSpace G)

/-- `ψ(G)` is second countable if `G` is. -/
instance [SecondCountableTopology G] : SecondCountableTopology (SubgroupClassSpace G) :=
  isOpenQuotientMap_mk.secondCountableTopology

/-- `ψ(G)` is metrizable for a second countable compact Hausdorff group. -/
instance [T2Space G] [SecondCountableTopology G] : MetrizableSpace (SubgroupClassSpace G) :=
  metrizableSpace_of_t3_secondCountable _

end Topology

end SubgroupClassSpace

/-- **The subset `φ(G) ⊆ ψ(G)`** of the classes `(H)` with finite `WH = NH/H` (tom Dieck,
*Transformation Groups*, Proposition IV.(3.2)(iii) (p. 249)); the condition is
`OrbitType.HasFiniteWeylGroup` for the orbit type of the class. -/
def finiteWeylClasses (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Set (SubgroupClassSpace G) :=
  {c | c.toOrbitType.HasFiniteWeylGroup}

@[simp]
theorem mk_mem_finiteWeylClasses_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : SubgroupSpace G} :
    SubgroupClassSpace.mk H ∈ finiteWeylClasses G ↔ Finite (NormalizerQuotient H.toSubgroup) :=
  Iff.rfl

/-! ### Choosing convergent families -/

/-- In a compact metrizable space let `C i` be closed sets such that every neighborhood of `x`
meets `C i` for all large `i`. Then there are points of `C i`, for large `i`, converging to
`x`. -/
theorem exists_tendsto_of_forall_eventually_inter_nonempty {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] {l : Filter ι} {C : ι → Set X} {x : X}
    (hC : ∀ i, IsClosed (C i)) (h : ∀ N ∈ 𝓝 x, ∀ᶠ i in l, (C i ∩ N).Nonempty) :
    ∃ y : ι → X, (∀ᶠ i in l, y i ∈ C i) ∧ Tendsto y l (𝓝 x) := by
  let _ := metrizableSpaceMetric X
  have hmin : ∀ i, ∃ y : X, (C i).Nonempty → y ∈ C i ∧ ∀ z ∈ C i, dist y x ≤ dist z x := fun i => by
    by_cases hi : (C i).Nonempty
    · obtain ⟨y, hy, hym⟩ := (hC i).isCompact.exists_isMinOn hi
        (f := fun z => dist z x) (by fun_prop)
      exact ⟨y, fun _ => ⟨hy, fun z hz => hym hz⟩⟩
    · exact ⟨x, fun h => absurd h hi⟩
  choose y hy using hmin
  refine ⟨y, ?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · filter_upwards [h univ univ_mem] with i hi
    exact (hy i (hi.mono inter_subset_left)).1
  · filter_upwards [h _ (Metric.ball_mem_nhds x hε)] with i hi
    obtain ⟨z, hz, hzx⟩ := hi
    exact ((hy i ⟨z, hz⟩).2 z hz).trans_lt hzx

/-! ### Subgroups near `H` -/

section Near

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The closed subgroups near `H` in `S(G)` are conjugate into `H` by elements near `1`** (tom
Dieck, *Transformation Groups*, Theorem I.(5.9) (p. 41), in the form used on p. 249). -/
theorem SubgroupSpace.eventually_exists_smul_le {H : SubgroupSpace G}
    (hH : SubconjugateNear H.toSubgroup) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ K in 𝓝 H, ∃ u ∈ U, u • K ≤ H := by
  obtain ⟨W, hW, -, h⟩ := hH U⁻¹ (inv_mem_nhds_one G hU)
  filter_upwards [(SubgroupSpace.hasBasis_nhds H).mem_of_mem hW] with K hK
  obtain ⟨u, hu, hle⟩ := h K.toSubgroup hK.1
  exact ⟨u⁻¹, hu, hle⟩

/-- If `K i → H` in `S(G)`, then there are `g i → 1` in `G` with `g i (K i) (g i)⁻¹ ⊆ H` for all
large `i` (tom Dieck, *Transformation Groups*, proof of Proposition IV.(3.3) (p. 249)). -/
theorem SubgroupSpace.exists_tendsto_one_smul_le [T2Space G] [SecondCountableTopology G]
    {ι : Type*} {l : Filter ι} {K : ι → SubgroupSpace G} {H : SubgroupSpace G}
    (hH : SubconjugateNear H.toSubgroup) (hK : Tendsto K l (𝓝 H)) :
    ∃ g : ι → G, (∀ᶠ i in l, g i • K i ≤ H) ∧ Tendsto g l (𝓝 1) := by
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  refine exists_tendsto_of_forall_eventually_inter_nonempty
    (C := fun i => {g : G | g • K i ≤ H}) (fun i => ?_) fun U hU => ?_
  · exact (SubgroupSpace.isClosed_setOf_le H).preimage (continuous_id.smul continuous_const)
  · filter_upwards [hK (SubgroupSpace.eventually_exists_smul_le hH hU)] with i hi
    obtain ⟨u, hu, hle⟩ := hi
    exact ⟨u, hle, hu⟩

/-- Every neighborhood of `H` in `S(G)` contains representatives `K ⊆ H` of all classes near
`(H)` in `ψ(G)`. -/
theorem SubgroupClassSpace.eventually_exists_le {H : SubgroupSpace G}
    (hH : SubconjugateNear H.toSubgroup) {N : Set (SubgroupSpace G)} (hN : N ∈ 𝓝 H) :
    ∀ᶠ c in 𝓝 (mk H), ∃ K ∈ N, K ≤ H ∧ mk K = c := by
  have hc : Tendsto (fun p : G × SubgroupSpace G => p.1 • p.2) (𝓝 1 ×ˢ 𝓝 H) (𝓝 H) := by
    have := (continuous_smul (M := G) (X := SubgroupSpace G)).tendsto (1, H)
    rwa [nhds_prod_eq, one_smul] at this
  obtain ⟨U, hU, N', hN', hUN⟩ := Filter.mem_prod_iff.1 (hc hN)
  refine Filter.mem_of_superset (isOpenQuotientMap_mk.isOpenMap.image_mem_nhds
    (inter_mem hN' (SubgroupSpace.eventually_exists_smul_le hH hU))) ?_
  rintro _ ⟨K, ⟨hKN, u, hu, hle⟩, rfl⟩
  exact ⟨u • K, hUN (mk_mem_prod hu hKN), hle, mk_smul u K⟩

/-- **Lifting convergence from `ψ(G)` to `S(G)`** (tom Dieck, *Transformation Groups*,
Proposition IV.(3.3) (p. 249)). If `(H i) → (H)` in `ψ(G)`, then there are closed subgroups `K i`
with `(K i) = (H i)` and `K i ⊆ H` for all large `i`, and `K i → H` in `S(G)`. -/
theorem SubgroupClassSpace.exists_tendsto_le [T2Space G] [SecondCountableTopology G]
    {ι : Type*} {l : Filter ι} {c : ι → SubgroupClassSpace G} {H : SubgroupSpace G}
    (hH : SubconjugateNear H.toSubgroup) (hc : Tendsto c l (𝓝 (mk H))) :
    ∃ K : ι → SubgroupSpace G, (∀ᶠ i in l, K i ≤ H ∧ mk (K i) = c i) ∧ Tendsto K l (𝓝 H) := by
  refine exists_tendsto_of_forall_eventually_inter_nonempty
    (C := fun i => {K : SubgroupSpace G | K ≤ H ∧ mk K = c i}) (fun i => ?_) fun N hN => ?_
  · exact (SubgroupSpace.isClosed_setOf_le H).inter (isClosed_singleton.preimage continuous_mk)
  · filter_upwards [hc (eventually_exists_le hH hN)] with i hi
    obtain ⟨K, hKN, hK⟩ := hi
    exact ⟨K, hK, hKN⟩

end Near

/-! ### Finite `WH` -/

section Weyl

variable {G : Type*} [Group G]

/-- `N(K)` acts on `(G/H)^K` through `WK`: if `WK` is finite and `(G/H)^K` has finitely many
`N(K)`-orbits, then `(G/H)^K` is finite. -/
theorem finite_fixedPointsNormalizer {K H : Subgroup G} (hK : Finite (NormalizerQuotient K))
    (h : Finite (orbitRel.Quotient (Subgroup.normalizer (K : Set G))
      (fixedPointsNormalizer K H))) :
    Finite (fixedPointsNormalizer K H) := by
  let f : orbitRel.Quotient (Subgroup.normalizer (K : Set G)) (fixedPointsNormalizer K H) ×
      NormalizerQuotient K → fixedPointsNormalizer K H := fun p => Quotient.out p.2 • p.1.out
  refine Finite.of_surjective f fun x => ?_
  have hx : (Quotient.mk (orbitRel _ _) (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
      (fixedPointsNormalizer K H)) x).out : orbitRel.Quotient _ _) = Quotient.mk _ x :=
    Quotient.out_eq _
  obtain ⟨n, hn⟩ := orbitRel_apply.1 (Quotient.exact hx.symm)
  refine ⟨(Quotient.mk _ x, (n : NormalizerQuotient K)), ?_⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul
    (K.subgroupOf (Subgroup.normalizer (K : Set G))) n
  change Quotient.out (n : NormalizerQuotient K) • Quotient.out _ = x
  rw [show Quotient.out (n : NormalizerQuotient K) = n * k from hk, mul_smul]
  have : (k : Subgroup.normalizer (K : Set G)) • (Quotient.mk (orbitRel _ _) x).out =
      (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
        (fixedPointsNormalizer K H)) x).out :=
    Subtype.ext ((Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
        (fixedPointsNormalizer K H)) x).out.2 (k : Subgroup.normalizer (K : Set G)) k.2)
  rw [this]
  exact hn

/-- `WH` acts freely on `(G/H)^H`: if `g K g⁻¹ ⊆ H` and `(G/H)^K` is finite, then `WH` is
finite. -/
theorem finite_normalizerQuotient_of_finite_fixedPointsNormalizer {K H : Subgroup G} {g : G}
    (hKH : K.map (MulAut.conj g).toMonoidHom ≤ H) (h : Finite (fixedPointsNormalizer K H)) :
    Finite (NormalizerQuotient H) := by
  have hmem : ∀ n : Subgroup.normalizer (H : Set G),
      ((g⁻¹ * n : G) : G ⧸ H) ∈ fixedPointsNormalizer K H := fun n => by
    rw [mem_fixedPointsNormalizer_mk_iff]
    intro k hk
    have h1 : g * k * g⁻¹ ∈ H := hKH ⟨k, hk, by simp⟩
    have h2 := (Subgroup.mem_normalizer_iff''.1 n.2 _).1 h1
    simpa [mul_assoc] using h2
  refine Finite.of_injective (fun q : NormalizerQuotient H => Quotient.liftOn' q
    (fun n => (⟨_, hmem n⟩ : fixedPointsNormalizer K H)) fun a b hab => Subtype.ext ?_) ?_
  · have h' : (a : G)⁻¹ * b ∈ H :=
      Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    refine QuotientGroup.eq.2 ?_
    simpa [mul_assoc] using h'
  · intro p q hpq
    induction p using QuotientGroup.induction_on with | H a => ?_
    induction q using QuotientGroup.induction_on with | H b => ?_
    have h' := QuotientGroup.eq.1 (congrArg Subtype.val hpq)
    refine QuotientGroup.eq.2 ?_
    change (a : G)⁻¹ * b ∈ H
    simpa [mul_assoc] using h'

/-- **`WK` finite and `(K) ≤ (H)` imply `WH` finite**, for closed subgroups of a compact Lie group
(tom Dieck, *Transformation Groups*, proof of Proposition IV.(3.2)(iii) (p. 249)). -/
theorem finite_normalizerQuotient_of_map_conj_le [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K H : Subgroup G}
    (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) (h : Finite (NormalizerQuotient K))
    {g : G} (hKH : K.map (MulAut.conj g).toMonoidHom ≤ H) : Finite (NormalizerQuotient H) := by
  refine finite_normalizerQuotient_of_finite_fixedPointsNormalizer hKH
    (finite_fixedPointsNormalizer h ?_)
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  exact finite_orbitRel_fixedPointsNormalizer_of_lieGroup (𝓡 d) hK hH

/-- For a compact Lie group, `(K) ≤ (H)` and `(K) ∈ φ(G)` imply `(H) ∈ φ(G)`. -/
theorem mem_finiteWeylClasses_of_le [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {c d : SubgroupClassSpace G}
    (hc : c ∈ finiteWeylClasses G) (h : c.toOrbitType ≤ d.toOrbitType) :
    d ∈ finiteWeylClasses G := by
  induction c using SubgroupClassSpace.ind with | h K => ?_
  induction d using SubgroupClassSpace.ind with | h H => ?_
  obtain ⟨g, hg⟩ := SubgroupClassSpace.toOrbitType_mk_le_mk_iff.1 h
  exact mk_mem_finiteWeylClasses_iff.2 (finite_normalizerQuotient_of_map_conj_le hG K.isClosed
    H.isClosed (mk_mem_finiteWeylClasses_iff.1 hc) hg)

end Weyl

/-! ### Compact Lie groups -/

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] in
/-- The closed subgroups of a compact Lie group satisfy the theorem of Montgomery and Zippin. -/
theorem SubgroupSpace.subconjugateNear (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) : SubconjugateNear H.toSubgroup :=
  subconjugateNear_of_isFiniteDimRealLieGroup hG _ H.isClosed

/-- **The space `ψ(G)` is countable** for a compact Lie group `G` (tom Dieck, *Transformation
Groups*, Proposition IV.(3.2)(ii) (p. 249), and Exercise I.(5.18) 8). -/
theorem countable_subgroupClassSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Countable (SubgroupClassSpace G) := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  -- the classes of the closed subgroups of `H`
  let B : Subgroup G → Set (SubgroupClassSpace G) := fun H =>
    {c | ∃ K : SubgroupSpace G, K.toSubgroup ≤ H ∧ SubgroupClassSpace.mk K = c}
  suffices h : (B ⊤).Countable by
    refine countable_univ_iff.1 (h.mono fun c _ => ?_)
    induction c using SubgroupClassSpace.ind with
    | h H => exact ⟨H, le_top, rfl⟩
  refine closedSubgroup_induction hG (P := fun H => (B H).Countable) (fun H hH ih => ?_) ⊤
    isClosed_univ
  let H' := SubgroupSpace.mk H hH
  obtain ⟨t, htH, htc, hcov⟩ := countable_cover_nhdsWithin
    (f := fun K : SubgroupSpace G => {L | ∃ u ∈ (univ : Set G), u • L ≤ K}) (s := Iio H')
    fun K _ => mem_nhdsWithin_of_mem_nhds
      (SubgroupSpace.eventually_exists_smul_le (K.subconjugateNear hG) univ_mem)
  refine ((countable_singleton (SubgroupClassSpace.mk H')).union
    (htc.biUnion fun K hK => ih K.toSubgroup K.isClosed (htH hK))).mono ?_
  rintro _ ⟨K, hKH, rfl⟩
  rcases eq_or_lt_of_le (show K ≤ H' from hKH) with rfl | hlt
  · exact Or.inl rfl
  · obtain ⟨L, hL, u, -, hu⟩ := mem_iUnion₂.1 (hcov hlt)
    exact Or.inr (mem_iUnion₂.2 ⟨L, hL, u • K, hu, SubgroupClassSpace.mk_smul u K⟩)

/-- **The space `ψ(G)` is totally disconnected** for a compact Lie group `G` (tom Dieck,
*Transformation Groups*, Proposition IV.(3.2)(ii) (p. 249)). -/
theorem totallyDisconnectedSpace_subgroupClassSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    TotallyDisconnectedSpace (SubgroupClassSpace G) := by
  have := hG.t2Space
  have := countable_subgroupClassSpace hG
  exact ⟨(countable_univ (α := SubgroupClassSpace G)).isTotallyDisconnected⟩

/-- For a compact Lie group the closed subgroups `H` with finite `WH` form a closed subset of
`S(G)` (tom Dieck, *Transformation Groups*, proof of Proposition IV.(3.2)(iii) (p. 249)). -/
theorem isClosed_setOf_finite_normalizerQuotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsClosed {H : SubgroupSpace G | Finite (NormalizerQuotient H.toSubgroup)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro H hH
  filter_upwards [SubgroupSpace.eventually_exists_smul_le (H.subconjugateNear hG) univ_mem]
    with K hK hKf
  obtain ⟨u, -, hu⟩ := hK
  exact hH (finite_normalizerQuotient_of_map_conj_le hG K.isClosed H.isClosed hKf hu)

/-- **The subspace `φ(G) ⊆ ψ(G)` is closed** for a compact Lie group `G` (tom Dieck,
*Transformation Groups*, Proposition IV.(3.2)(iii) (p. 249)). -/
theorem isClosed_finiteWeylClasses (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsClosed (finiteWeylClasses G) := by
  rw [← SubgroupClassSpace.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage]
  exact isClosed_setOf_finite_normalizerQuotient hG

end Lie

end TopComb
