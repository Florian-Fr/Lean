module

public import TopComb.TransformationGroups.SubgroupSpace.Classes
public import TopComb.LieGroups.Finiteness.DerivedLength

/-!
# Continuity of the derived subgroup and of the solvable residual

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.7, Propositions (7.2) and
(7.3), p. 267. Let `G` be a compact Lie group and `S(G)` the space of closed subgroups
(`SubgroupSpace G`).

* `SubgroupSpace.tendsto_iff_inter_nonempty`: convergence `K i → H` in `S(G)` in terms of the
  neighborhoods of the points of `H` and the neighborhoods `U H` of `H`;
* `SubgroupSpace.closedDerived H n`, `SubgroupSpace.solvableResidual H`: the terms `H⁽ⁿ⁾` of the
  closed derived series and `H_s`, as elements of `S(G)`;
* `SubgroupSpace.continuous_closedDerived`, `SubgroupSpace.continuous_solvableResidual`: the maps
  `H ↦ H⁽ⁿ⁾` and `H ↦ H_s` are continuous;
* `isClosed_perfectSubgroups`: the set `P` of the perfect closed subgroups is closed;
* `SubgroupClassSpace.solvableResidual`: the induced continuous map `(H) ↦ (H_s)` of `ψ(G)`;
* `isClosed_setOf_solvableResidual_eq`, `isClosed_setOf_isConj_solvableResidual`: the sets
  `{K | K_s = H}` and `{K | K_s ∼ H}` are closed.

The limit of the derived subgroups `K_i⁽¹⁾` contains all commutators of `H = lim K_i`. On the other
hand the `K_i` are conjugate into `H` by elements close to `1`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Pointwise TopologicalSpace
open scoped commutatorElement

namespace TopComb

namespace SubgroupSpace

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Convergence in `S(G)`**: `K i → H` exactly when every neighborhood of a point of `H` meets
`K i` for all large `i`, and `K i ⊆ U H` for every neighborhood `U` of `1` and all large `i`. -/
theorem tendsto_iff_inter_nonempty {ι : Type*} {l : Filter ι} {K : ι → SubgroupSpace G}
    {H : SubgroupSpace G} :
    Tendsto K l (𝓝 H) ↔ (∀ x ∈ H, ∀ N ∈ 𝓝 x, ∀ᶠ i in l, ((K i : Set G) ∩ N).Nonempty) ∧
      ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, (K i : Set G) ⊆ U * H := by
  rw [tendsto_iff]
  constructor
  · refine fun h => ⟨fun x hx N hN => ?_, fun U hU => (h U hU).mono fun _ h => h.1⟩
    have hU : (fun u : G => u⁻¹ * x) ⁻¹' N ∈ 𝓝 (1 : G) :=
      ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hN)
    filter_upwards [h _ hU] with i hi
    obtain ⟨u, hu, k, hk, rfl⟩ := hi.2 hx
    exact ⟨k, hk, by simpa using hu⟩
  · rintro ⟨h1, h2⟩ U hU
    refine (h2 U hU).and ?_
    obtain ⟨V, hV, hV1, hVU⟩ := exists_isOpen_mul_inv_mem hU
    obtain ⟨t, ht, htc⟩ := H.isClosed.isCompact.elim_nhds_subcover (fun h : G => (· * h⁻¹) ⁻¹' V)
      fun h _ => (hV.preimage (continuous_mul_const _)).mem_nhds (by simpa using hV1)
    have := (eventually_all_finset t).2 fun g hg => h1 g (ht g hg) ((· * g⁻¹) ⁻¹' V)
      ((hV.preimage (continuous_mul_const _)).mem_nhds (by simpa using hV1))
    filter_upwards [this] with i hi x hx
    obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 (htc hx)
    obtain ⟨k, hk, hkg⟩ := hi g hg
    refine ⟨x * k⁻¹, ?_, k, hk, by simp⟩
    simpa [mul_assoc] using hVU _ hxg _ hkg

end Compact

/-! ### The closed derived series in `S(G)` -/

section Derived

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The term `H⁽ⁿ⁾` of the closed derived series of a closed subgroup `H`, as an element of
`S(G)`. -/
def closedDerived (n : ℕ) (H : SubgroupSpace G) : SubgroupSpace G :=
  mk (closedDerivedSeries H.toSubgroup n) (isClosed_closedDerivedSeries H.isClosed n)

/-- The subgroup underlying `H⁽ⁿ⁾` is the `n`-th term of the closed derived series. -/
@[simp]
theorem toSubgroup_closedDerived (n : ℕ) (H : SubgroupSpace G) :
    (H.closedDerived n).toSubgroup = closedDerivedSeries H.toSubgroup n := rfl

/-- The solvable residual `H_s` of a closed subgroup `H`, the smallest closed normal subgroup of
`H` with solvable quotient, as an element of `S(G)`. -/
def solvableResidual (H : SubgroupSpace G) : SubgroupSpace G :=
  mk (closedSolvableResidual H.toSubgroup) (isClosed_closedSolvableResidual H.isClosed)

/-- The subgroup underlying `H_s`. -/
@[simp]
theorem toSubgroup_solvableResidual (H : SubgroupSpace G) :
    H.solvableResidual.toSubgroup = closedSolvableResidual H.toSubgroup := rfl

/-- `(H⁽ⁿ⁾)⁽¹⁾ = H⁽ⁿ⁺¹⁾`. -/
theorem closedDerived_one_closedDerived (n : ℕ) (H : SubgroupSpace G) :
    (H.closedDerived n).closedDerived 1 = H.closedDerived (n + 1) :=
  toSubgroup_injective (closedDerivedSeries_add _ n 1)

/-- `(g H g⁻¹)⁽ⁿ⁾ = g H⁽ⁿ⁾ g⁻¹`. -/
theorem closedDerived_smul (n : ℕ) (g : G) (H : SubgroupSpace G) :
    (g • H).closedDerived n = g • H.closedDerived n :=
  toSubgroup_injective (closedDerivedSeries_map (isClosedEmbedding_conj g) _ n)

/-- `(g H g⁻¹)_s = g H_s g⁻¹`. -/
theorem solvableResidual_smul (g : G) (H : SubgroupSpace G) :
    (g • H).solvableResidual = g • H.solvableResidual :=
  toSubgroup_injective (closedSolvableResidual_map_conj g _)

/-- `H_s ≤ H`. -/
theorem solvableResidual_le (H : SubgroupSpace G) : H.solvableResidual ≤ H :=
  closedSolvableResidual_le H.toSubgroup

end Derived

/-! ### Continuity -/

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The derived subgroup is lower semicontinuous**: if `K i → H` in `S(G)`, then every
neighborhood of a point of `H⁽¹⁾` meets `K i⁽¹⁾` for all large `i`. -/
theorem eventually_closedDerived_inter_nonempty {ι : Type*} {l : Filter ι}
    {K : ι → SubgroupSpace G} {H : SubgroupSpace G} (hK : Tendsto K l (𝓝 H)) {x : G}
    (hx : x ∈ H.closedDerived 1) {N : Set G} (hN : N ∈ 𝓝 x) :
    ∀ᶠ i in l, (((K i).closedDerived 1 : Set G) ∩ N).Nonempty := by
  rw [tendsto_iff_inter_nonempty] at hK
  -- the points all of whose neighborhoods meet the groups `K i⁽¹⁾` form a closed subgroup
  let L : Subgroup G :=
    { carrier := {y | ∀ N ∈ 𝓝 y, ∀ᶠ i in l, (((K i).closedDerived 1 : Set G) ∩ N).Nonempty}
      one_mem' := fun N hN => Eventually.of_forall fun i => ⟨1, one_mem _, mem_of_mem_nhds hN⟩
      mul_mem' := fun {a b} ha hb N hN => by
        have hm : (fun p : G × G => p.1 * p.2) ⁻¹' N ∈ 𝓝 (a, b) :=
          continuous_mul.continuousAt.preimage_mem_nhds hN
        rw [nhds_prod_eq, mem_prod_iff] at hm
        obtain ⟨A, hA, B, hB, hAB⟩ := hm
        filter_upwards [ha A hA, hb B hB] with i ⟨p, hp, hpA⟩ ⟨q, hq, hqB⟩
        exact ⟨p * q, mul_mem hp hq, hAB (mk_mem_prod hpA hqB)⟩
      inv_mem' := fun {a} ha N hN => by
        filter_upwards [ha _ (continuous_inv.continuousAt.preimage_mem_nhds hN)] with i ⟨p, hp, h⟩
        exact ⟨p⁻¹, inv_mem hp, h⟩ }
  have hL : IsClosed (L : Set G) := by
    refine isClosed_iff_nhds.2 fun y hy N hN => ?_
    obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
    obtain ⟨z, hzO, hz⟩ := hy O (hO.mem_nhds hyO)
    exact (hz O (hO.mem_nhds hzO)).mono fun i h => h.mono (inter_subset_inter_right _ hON)
  have hc : ⁅H.toSubgroup, H.toSubgroup⁆ ≤ L := by
    rw [Subgroup.commutator_le]
    intro a ha b hb N hN
    have hm : (fun p : G × G => ⁅p.1, p.2⁆) ⁻¹' N ∈ 𝓝 (a, b) := by
      have : Continuous fun p : G × G => ⁅p.1, p.2⁆ := by
        simp only [commutatorElement_def]
        fun_prop
      exact this.continuousAt.preimage_mem_nhds hN
    rw [nhds_prod_eq, mem_prod_iff] at hm
    obtain ⟨A, hA, B, hB, hAB⟩ := hm
    filter_upwards [hK.1 a ha A hA, hK.1 b hb B hB] with i ⟨p, hp, hpA⟩ ⟨q, hq, hqB⟩
    exact ⟨⁅p, q⁆, Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hp hq),
      hAB (mk_mem_prod hpA hqB)⟩
  exact Subgroup.topologicalClosure_minimal _ hc hL hx N hN

/-- **`H ↦ H⁽¹⁾` is continuous** on the space of closed subgroups of a compact Lie group (tom
Dieck, *Transformation Groups*, Proposition IV.(7.2) (p. 267)). -/
theorem continuous_closedDerived_one (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Continuous (closedDerived (G := G) 1) := by
  refine continuous_iff_continuousAt.2 fun H => ?_
  refine tendsto_iff_inter_nonempty.2 ⟨fun x hx N hN =>
    eventually_closedDerived_inter_nonempty tendsto_id hx hN, fun U hU => ?_⟩
  -- `u K u⁻¹ ⊆ H` with `u` near `1` gives `K⁽¹⁾ ⊆ u⁻¹ H⁽¹⁾ u ⊆ U H⁽¹⁾`
  have h1 : ∀ᶠ u in 𝓝 (1 : G),
      ((u⁻¹ • H.closedDerived 1 : SubgroupSpace G) : Set G) ⊆ U * H.closedDerived 1 := by
    have hc : Tendsto (fun u : G => u⁻¹ • H.closedDerived 1) (𝓝 1) (𝓝 (H.closedDerived 1)) := by
      have : Continuous fun u : G => u⁻¹ • H.closedDerived 1 := by fun_prop
      simpa using this.tendsto 1
    exact (tendsto_iff.1 hc U hU).mono fun _ h => h.1
  filter_upwards [eventually_exists_smul_le (H.subconjugateNear hG) h1] with K ⟨u, hu, hKH⟩
  refine subset_trans ?_ hu
  have : K ≤ u⁻¹ • H := by rwa [← smul_le_iff]
  rw [← closedDerived_smul]
  exact closedDerivedSeries_mono this 1

/-- **The maps `H ↦ H⁽ⁿ⁾` are continuous.** -/
theorem continuous_closedDerived (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (n : ℕ) :
    Continuous (closedDerived (G := G) n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    exact ((continuous_closedDerived_one hG).comp ih).congr (closedDerived_one_closedDerived n)

/-- For a compact Lie group there is `n` with `H⁽ⁿ⁾ = H_s` for all closed subgroups `H`. -/
theorem exists_closedDerived_eq_solvableResidual
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ n, closedDerived (G := G) n = solvableResidual := by
  obtain ⟨n, hn⟩ := exists_forall_closedDerivedSeries_eq hG
  exact ⟨n, funext fun H => toSubgroup_injective (hn H.toSubgroup H.isClosed n le_rfl)⟩

/-- **`H ↦ H_s` is continuous** on the space of closed subgroups of a compact Lie group (tom Dieck,
*Transformation Groups*, Proposition IV.(7.2) (p. 267)). -/
theorem continuous_solvableResidual (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Continuous (solvableResidual (G := G)) := by
  obtain ⟨n, hn⟩ := exists_closedDerived_eq_solvableResidual hG
  exact hn ▸ continuous_closedDerived hG n

/-- `(H_s)_s = H_s`. -/
theorem solvableResidual_solvableResidual (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) : H.solvableResidual.solvableResidual = H.solvableResidual :=
  toSubgroup_injective ((closedSolvableResidual_eq_self_iff
    H.solvableResidual.isClosed).2 (closedDerivedSeries_one_closedSolvableResidual hG H.isClosed))

end Lie

end SubgroupSpace

/-! ### Perfect subgroups -/

section Perfect

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The set `P ⊆ S(G)` of the perfect closed subgroups**, those with `H⁽¹⁾ = H` (tom Dieck,
*Transformation Groups*, p. 266). -/
def perfectSubgroups : Set (SubgroupSpace G) := {H | H.closedDerived 1 = H}

variable {G}

/-- `H` is perfect if and only if the closure of its commutator subgroup is `H`. -/
theorem mem_perfectSubgroups_iff {H : SubgroupSpace G} :
    H ∈ perfectSubgroups G ↔ closedDerivedSeries H.toSubgroup 1 = H.toSubgroup :=
  SubgroupSpace.toSubgroup_inj.symm

/-- `H` is perfect if and only if `H_s = H`. -/
theorem mem_perfectSubgroups_iff_solvableResidual_eq {H : SubgroupSpace G} :
    H ∈ perfectSubgroups G ↔ H.solvableResidual = H :=
  (mem_perfectSubgroups_iff.trans
    (closedSolvableResidual_eq_self_iff (H := H.toSubgroup) H.isClosed).symm).trans
    (SubgroupSpace.toSubgroup_inj (H := H.solvableResidual) (K := H))

variable [CompactSpace G]

/-- `H_s` is perfect. -/
theorem solvableResidual_mem_perfectSubgroups (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) : H.solvableResidual ∈ perfectSubgroups G :=
  mem_perfectSubgroups_iff_solvableResidual_eq.2 (H.solvableResidual_solvableResidual hG)

/-- **The set of the perfect subgroups is closed in `S(G)`** (tom Dieck, *Transformation Groups*,
Proposition IV.(7.2) (p. 267)). -/
theorem isClosed_perfectSubgroups (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsClosed (perfectSubgroups G) :=
  have := hG.t2Space
  isClosed_eq (SubgroupSpace.continuous_closedDerived_one hG) continuous_id

/-- **`(H) ↦ (H_s)`** as a map of the space `ψ(G)` of conjugacy classes. -/
def SubgroupClassSpace.solvableResidual (c : SubgroupClassSpace G) : SubgroupClassSpace G :=
  Quotient.map' SubgroupSpace.solvableResidual (fun H K h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 h
    exact orbitRel_apply.2 ⟨g, (SubgroupSpace.solvableResidual_smul g K).symm⟩) c

omit [CompactSpace G] in
/-- `((H))_s = (H_s)`. -/
@[simp]
theorem SubgroupClassSpace.solvableResidual_mk (H : SubgroupSpace G) :
    (mk H).solvableResidual = mk H.solvableResidual := rfl

/-- `(H) ↦ (H_s)` is continuous on `ψ(G)`. -/
theorem SubgroupClassSpace.continuous_solvableResidual
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Continuous (SubgroupClassSpace.solvableResidual (G := G)) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (continuous_mk.comp (SubgroupSpace.continuous_solvableResidual hG))

/-- **The set `{K | K_s = H}` is closed in `S(G)`** (tom Dieck, *Transformation Groups*,
Proposition IV.(7.3) (p. 267)); it is empty unless `H` is perfect. -/
theorem isClosed_setOf_solvableResidual_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) : IsClosed {K : SubgroupSpace G | K.solvableResidual = H} :=
  have := hG.t2Space
  isClosed_singleton.preimage (SubgroupSpace.continuous_solvableResidual hG)

/-- **The set `{K | K_s ∼ H}` of the closed subgroups whose solvable residual is conjugate to `H` is
closed in `S(G)`** (tom Dieck, *Transformation Groups*, Proposition IV.(7.3) (p. 267)). -/
theorem isClosed_setOf_isConj_solvableResidual
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : SubgroupSpace G) :
    IsClosed {K : SubgroupSpace G | ∃ g : G, g • H = K.solvableResidual} := by
  have := hG.t2Space
  have h : IsClosed {K : SubgroupSpace G |
      SubgroupClassSpace.mk K.solvableResidual = SubgroupClassSpace.mk H} :=
    isClosed_singleton.preimage
      (SubgroupClassSpace.continuous_mk.comp (SubgroupSpace.continuous_solvableResidual hG))
  simpa only [SubgroupClassSpace.mk_eq_mk_iff] using h

end Perfect

end TopComb
