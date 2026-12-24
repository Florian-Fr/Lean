module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# The space of closed subgroups of a compact group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.3, pp. 248–249. For a compact
group `G`, the set `S(G)` of closed subgroups is topologized as a subspace of the space
`TopologicalSpace.NonemptyCompacts G` of nonempty compact subsets with the Vietoris topology. No
metric on `G` is chosen. For every metric on `G` that defines the topology of `G`, the Vietoris
topology is the topology of the Hausdorff metric, so the topology of `S(G)` is the one of the
Hausdorff metric (`SubgroupSpace.tendsto_iff_hausdorffDist`), whatever the metric is.

* `SubgroupSpace G`: the closed subgroups of `G`, with this topology for compact `G`;
* `isClosed_setOf_subgroup_nonemptyCompacts`: in the space of nonempty compact subsets of a
  Hausdorff topological group, the subgroups form a closed set;
* `SubgroupSpace.isClosedEmbedding_toNonemptyCompacts` and the instances: for compact Hausdorff
  `G`, the space `S(G)` is compact and Hausdorff, second countable if `G` is, and then metrizable;
* `SubgroupSpace.continuousSMul`: the conjugation action `G × S(G) → S(G)`, `(g, H) ↦ g H g⁻¹`,
  is continuous;
* `SubgroupSpace.hasBasis_nhds`: the sets `{K | K ⊆ U H, H ⊆ U K}`, `U` a neighborhood of `1`,
  form a basis of the neighborhoods of `H`; `SubgroupSpace.tendsto_iff` is convergence in these
  terms, and `SubgroupSpace.tendsto_top_iff` the case of convergence to `G`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Pointwise TopologicalSpace

namespace TopComb

/-! ### Closed subgroups -/

/-- **The set `S(G)` of closed subgroups** of a topological group `G` (tom Dieck, *Transformation
Groups*, Section IV.3 (p. 248)). For compact `G` it carries the topology induced from the space of
nonempty compact subsets of `G`. -/
def SubgroupSpace (G : Type*) [Group G] [TopologicalSpace G] : Type _ := ClosedSubgroup G

namespace SubgroupSpace

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

instance : SetLike (SubgroupSpace G) G := inferInstanceAs (SetLike (ClosedSubgroup G) G)

instance : SubgroupClass (SubgroupSpace G) G :=
  inferInstanceAs (SubgroupClass (ClosedSubgroup G) G)

instance : SemilatticeInf (SubgroupSpace G) :=
  inferInstanceAs (SemilatticeInf (ClosedSubgroup G))

/-- The closed subgroup `H` as an element of `S(G)`. -/
def mk (H : Subgroup G) (hH : IsClosed (H : Set G)) : SubgroupSpace G := ⟨H, hH⟩

/-- The subgroup underlying an element of `S(G)`. -/
def toSubgroup (H : SubgroupSpace G) : Subgroup G := ClosedSubgroup.toSubgroup H

instance : CoeOut (SubgroupSpace G) (Subgroup G) := ⟨toSubgroup⟩

@[simp]
theorem toSubgroup_mk (H : Subgroup G) (hH : IsClosed (H : Set G)) : (mk H hH).toSubgroup = H :=
  rfl

@[simp]
theorem coe_mk (H : Subgroup G) (hH : IsClosed (H : Set G)) : (mk H hH : Set G) = H :=
  rfl

@[simp]
theorem coe_toSubgroup (H : SubgroupSpace G) : (H.toSubgroup : Set G) = H :=
  rfl

@[simp]
theorem mem_toSubgroup {H : SubgroupSpace G} {g : G} : g ∈ H.toSubgroup ↔ g ∈ H :=
  Iff.rfl

@[simp]
theorem mem_mk {H : Subgroup G} {hH : IsClosed (H : Set G)} {g : G} : g ∈ mk H hH ↔ g ∈ H :=
  Iff.rfl

theorem isClosed (H : SubgroupSpace G) : IsClosed (H : Set G) := ClosedSubgroup.isClosed' H

@[ext]
theorem ext {H K : SubgroupSpace G} (h : ∀ g, g ∈ H ↔ g ∈ K) : H = K := SetLike.ext h

theorem toSubgroup_injective : Function.Injective (toSubgroup (G := G)) :=
  ClosedSubgroup.toSubgroup_injective

@[simp]
theorem toSubgroup_inj {H K : SubgroupSpace G} : H.toSubgroup = K.toSubgroup ↔ H = K :=
  toSubgroup_injective.eq_iff

@[simp]
theorem toSubgroup_le_toSubgroup {H K : SubgroupSpace G} :
    H.toSubgroup ≤ K.toSubgroup ↔ H ≤ K :=
  Iff.rfl

theorem coe_subset_coe {H K : SubgroupSpace G} : (H : Set G) ⊆ K ↔ H ≤ K :=
  Iff.rfl

/-- The whole group `G ∈ S(G)`. -/
instance : OrderTop (SubgroupSpace G) where
  top := mk ⊤ isClosed_univ
  le_top _ _ _ := Subgroup.mem_top _

@[simp]
theorem toSubgroup_top : (⊤ : SubgroupSpace G).toSubgroup = ⊤ := rfl

@[simp]
theorem coe_top : ((⊤ : SubgroupSpace G) : Set G) = univ := rfl

@[simp]
theorem mem_top (g : G) : g ∈ (⊤ : SubgroupSpace G) := Subgroup.mem_top g

end Basic

/-! ### The conjugation action -/

section Action

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The conjugation action** `(g, H) ↦ g H g⁻¹` of `G` on `S(G)`. -/
instance : MulAction G (SubgroupSpace G) where
  smul g H := mk (H.toSubgroup.map (MulAut.conj g).toMonoidHom) (by
    rw [Subgroup.coe_map]
    exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isClosedMap _ H.isClosed)
  one_smul H := toSubgroup_injective (by
    change H.toSubgroup.map (MulAut.conj (1 : G)).toMonoidHom = _
    rw [map_one]
    exact Subgroup.map_id _)
  mul_smul a b H := toSubgroup_injective (by
    change H.toSubgroup.map (MulAut.conj (a * b)).toMonoidHom =
      (H.toSubgroup.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom
    rw [Subgroup.map_map, map_mul]
    rfl)

theorem toSubgroup_smul (g : G) (H : SubgroupSpace G) :
    (g • H).toSubgroup = H.toSubgroup.map (MulAut.conj g).toMonoidHom :=
  rfl

theorem coe_smul (g : G) (H : SubgroupSpace G) :
    ((g • H : SubgroupSpace G) : Set G) = (fun x => g * x * g⁻¹) '' H :=
  rfl

theorem mem_smul_iff {g x : G} {H : SubgroupSpace G} : x ∈ g • H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (MulAut.conj g).toMonoidHom y * g = y := by
      simp [MulAut.conj_apply, mul_assoc]
    rwa [this]
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem smul_mono (g : G) {H K : SubgroupSpace G} (h : H ≤ K) : g • H ≤ g • K := fun _ hx =>
  mem_smul_iff.2 (h (mem_smul_iff.1 hx))

theorem smul_le_smul_iff (g : G) {H K : SubgroupSpace G} : g • H ≤ g • K ↔ H ≤ K :=
  ⟨fun h => by simpa using smul_mono g⁻¹ h, smul_mono g⟩

theorem smul_le_iff (g : G) {H K : SubgroupSpace G} : g • H ≤ K ↔ H ≤ g⁻¹ • K := by
  rw [← smul_le_smul_iff g⁻¹, inv_smul_smul]

@[simp]
theorem smul_top (g : G) : g • (⊤ : SubgroupSpace G) = ⊤ := by
  ext x
  simp [mem_smul_iff]

end Action

/-! ### The topology -/

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A closed subgroup of a compact group as a nonempty compact subset. -/
def toNonemptyCompacts [CompactSpace G] (H : SubgroupSpace G) : NonemptyCompacts G :=
  ⟨⟨H, H.isClosed.isCompact⟩, ⟨1, one_mem H⟩⟩

@[simp]
theorem coe_toNonemptyCompacts [CompactSpace G] (H : SubgroupSpace G) :
    (H.toNonemptyCompacts : Set G) = H :=
  rfl

/-- **The topology of `S(G)`** for a compact group `G`, induced from the Vietoris topology on the
nonempty compact subsets of `G`; for every metric on `G` that defines the topology of `G`, it is
the topology of the Hausdorff metric. -/
instance [CompactSpace G] : TopologicalSpace (SubgroupSpace G) :=
  .induced toNonemptyCompacts inferInstance

theorem toNonemptyCompacts_injective [CompactSpace G] :
    Function.Injective (toNonemptyCompacts (G := G)) := fun _ _ h =>
  SetLike.coe_injective (congrArg (fun K : NonemptyCompacts G => (K : Set G)) h)

/-- `S(G)` is a subspace of the space of nonempty compact subsets of `G`. -/
theorem isEmbedding_toNonemptyCompacts [CompactSpace G] :
    IsEmbedding (toNonemptyCompacts (G := G)) :=
  ⟨⟨rfl⟩, toNonemptyCompacts_injective⟩

theorem continuous_toNonemptyCompacts [CompactSpace G] :
    Continuous (toNonemptyCompacts (G := G)) :=
  isEmbedding_toNonemptyCompacts.continuous

end Topology

end SubgroupSpace

/-- **Limits of subgroups are subgroups** (tom Dieck, *Transformation Groups*,
Proposition IV.(3.2)(i) (p. 249), for every Hausdorff topological group). The compact subgroups
form a closed set in the space of nonempty compact subsets: `K` is a subgroup exactly when
`K K⁻¹ ⊆ K`, `K ↦ K K⁻¹` is continuous, and the inclusion relation is closed. -/
theorem isClosed_setOf_subgroup_nonemptyCompacts (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    IsClosed {K : NonemptyCompacts G | ∃ H : Subgroup G, (H : Set G) = K} := by
  have hd : Continuous fun p : G × G => p.1 * p.2⁻¹ := by fun_prop
  let D : NonemptyCompacts G → NonemptyCompacts G := fun K => (K ×ˢ K).map _ hd
  have hD : Continuous D := by
    refine hd.nonemptyCompacts_map.comp ?_
    exact NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have : {K : NonemptyCompacts G | ∃ H : Subgroup G, (H : Set G) = K} = {K | D K ≤ K} := by
    ext K
    constructor
    · rintro ⟨H, hH⟩ _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      change a * b⁻¹ ∈ (K : Set G)
      change a ∈ (K : Set G) at ha
      change b ∈ (K : Set G) at hb
      rw [← hH] at ha hb ⊢
      exact H.mul_mem ha (H.inv_mem hb)
    · intro h
      have h' : ∀ a ∈ (K : Set G), ∀ b ∈ (K : Set G), a * b⁻¹ ∈ (K : Set G) := fun a ha b hb =>
        h ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      obtain ⟨x, hx⟩ := K.nonempty
      have h1 : (1 : G) ∈ (K : Set G) := by simpa using h' x hx x hx
      have hi : ∀ a ∈ (K : Set G), a⁻¹ ∈ (K : Set G) := fun a ha => by simpa using h' 1 h1 a ha
      exact ⟨{ carrier := K
               mul_mem' := fun {a b} ha hb => by simpa using h' a ha b⁻¹ (hi b hb)
               one_mem' := h1
               inv_mem' := fun {a} ha => hi a ha }, rfl⟩
  rw [this]
  exact isClosed_le hD continuous_id

namespace SubgroupSpace

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **`S(G)` is a closed subset of the space of nonempty compact subsets** (tom Dieck,
*Transformation Groups*, Proposition IV.(3.2)(i) (p. 249)), for every compact Hausdorff group. -/
theorem isClosedEmbedding_toNonemptyCompacts [T2Space G] :
    IsClosedEmbedding (toNonemptyCompacts (G := G)) := by
  refine ⟨isEmbedding_toNonemptyCompacts, ?_⟩
  convert isClosed_setOf_subgroup_nonemptyCompacts G using 1
  ext K
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H.toSubgroup, rfl⟩
  · rintro ⟨H, hH⟩
    exact ⟨mk H (hH ▸ K.isCompact.isClosed), NonemptyCompacts.ext hH⟩

/-- `S(G)` is compact. -/
instance [T2Space G] : CompactSpace (SubgroupSpace G) :=
  isClosedEmbedding_toNonemptyCompacts.compactSpace

omit [IsTopologicalGroup G] in
/-- `S(G)` is Hausdorff. -/
instance [T2Space G] : T2Space (SubgroupSpace G) :=
  isEmbedding_toNonemptyCompacts.t2Space

omit [IsTopologicalGroup G] in
/-- `S(G)` is second countable if `G` is. -/
instance [SecondCountableTopology G] : SecondCountableTopology (SubgroupSpace G) :=
  isEmbedding_toNonemptyCompacts.secondCountableTopology

/-- `S(G)` is metrizable for a second countable compact Hausdorff group `G`. -/
instance [T2Space G] [SecondCountableTopology G] : MetrizableSpace (SubgroupSpace G) :=
  metrizableSpace_of_t3_secondCountable _

/-- **Conjugation of closed subgroups is continuous** (tom Dieck, *Transformation Groups*,
Proposition IV.(3.2)(ii) (p. 249)): the action `G × S(G) → S(G)`, `(g, H) ↦ g H g⁻¹`, is
continuous. -/
instance continuousSMul : ContinuousSMul G (SubgroupSpace G) where
  continuous_smul := by
    have hc : Continuous fun p : (G × SubgroupSpace G) × G => p.1.1 * p.2 * p.1.1⁻¹ := by fun_prop
    rw [isEmbedding_toNonemptyCompacts.continuous_iff]
    exact Continuous.nonemptyCompacts_map' (g := fun (p : G × SubgroupSpace G) x =>
      p.1 * x * p.1⁻¹) (continuous_toNonemptyCompacts.comp continuous_snd) hc

omit [IsTopologicalGroup G] in
/-- For `K` closed, `{H ∈ S(G) | H ⊆ K}` is closed. -/
theorem isClosed_setOf_le (K : SubgroupSpace G) : IsClosed {H : SubgroupSpace G | H ≤ K} :=
  (NonemptyCompacts.isClosed_subsets_of_isClosed K.isClosed).preimage
    continuous_toNonemptyCompacts

/-! ### Neighborhoods and convergence -/

omit [CompactSpace G] in
/-- Every neighborhood `U` of `1` contains `V V⁻¹` for an open neighborhood `V` of `1`. -/
theorem exists_isOpen_mul_inv_mem {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a * b⁻¹ ∈ U := by
  have hm : (fun p : G × G => p.1 * p.2⁻¹) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) := by
    refine ContinuousAt.preimage_mem_nhds (by fun_prop) ?_
    simpa using hU
  obtain ⟨V, ⟨hV1, hV⟩, hVU⟩ := (nhds_basis_opens (1 : G)).prod_self.mem_iff.1
    (by rwa [nhds_prod_eq] at hm)
  exact ⟨V, hV, hV1, fun a ha b hb => hVU (mk_mem_prod ha hb)⟩

/-- **Neighborhoods in `S(G)`**: the sets `{K | K ⊆ U H, H ⊆ U K}`, for `U` a neighborhood of `1`
in `G`, form a basis of the neighborhoods of `H`. -/
theorem hasBasis_nhds (H : SubgroupSpace G) :
    (𝓝 H).HasBasis (fun U : Set G => U ∈ 𝓝 (1 : G))
      fun U => {K : SubgroupSpace G | (K : Set G) ⊆ U * H ∧ (H : Set G) ⊆ U * K} := by
  refine ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
  · obtain ⟨N', hN', hN'N⟩ := (mem_nhds_induced _ _ _).1 hN
    obtain ⟨O, hON', hO, hHO⟩ := mem_nhds_iff.1 hN'
    -- reduce to the subbasis of the Vietoris topology
    have hgen : ∀ s : Set (Set G), (∃ O : Set (Set G), IsOpen[TopologicalSpace.vietoris G] O ∧
        (H : Set G) ∈ O ∧ O ⊆ s) → ∃ U ∈ 𝓝 (1 : G), ∀ K : SubgroupSpace G,
          (K : Set G) ⊆ U * H → (H : Set G) ⊆ U * K → (K : Set G) ∈ s := by
      rintro s ⟨O, hO, hHO, hOs⟩
      have : ∃ U ∈ 𝓝 (1 : G), ∀ K : SubgroupSpace G,
          (K : Set G) ⊆ U * H → (H : Set G) ⊆ U * K → (K : Set G) ∈ O := by
        clear hOs
        induction hO with
        | basic O hO =>
          rcases hO with ⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩
          · obtain ⟨U, hU, hUW⟩ := compact_open_separated_mul_left H.isClosed.isCompact hW hHO
            exact ⟨U, hU, fun K hK _ => hK.trans hUW⟩
          · obtain ⟨h, hhH, hhW⟩ := hHO
            have hU : (fun u : G => u⁻¹ * h) ⁻¹' W ∈ 𝓝 (1 : G) := by
              refine ContinuousAt.preimage_mem_nhds (by fun_prop) ?_
              simpa using hW.mem_nhds hhW
            refine ⟨_, hU, fun K _ hK => ?_⟩
            obtain ⟨u, hu, k, hk, huk⟩ := hK hhH
            refine ⟨k, hk, ?_⟩
            have : u⁻¹ * h = k := by rw [← huk]; simp
            rw [← this]
            exact hu
        | univ => exact ⟨univ, univ_mem, fun _ _ _ => mem_univ _⟩
        | inter s t _ _ ihs iht =>
          obtain ⟨U, hU, h⟩ := ihs hHO.1
          obtain ⟨V, hV, h'⟩ := iht hHO.2
          exact ⟨U ∩ V, inter_mem hU hV, fun K h1 h2 =>
            ⟨h K (h1.trans (mul_subset_mul_right inter_subset_left))
                (h2.trans (mul_subset_mul_right inter_subset_left)),
              h' K (h1.trans (mul_subset_mul_right inter_subset_right))
                (h2.trans (mul_subset_mul_right inter_subset_right))⟩⟩
        | sUnion S _ ih =>
          obtain ⟨s, hs, hHs⟩ := hHO
          obtain ⟨U, hU, h⟩ := ih s hs hHs
          exact ⟨U, hU, fun K h1 h2 => ⟨s, hs, h K h1 h2⟩⟩
      obtain ⟨U, hU, h⟩ := this
      exact ⟨U, hU, fun K h1 h2 => hOs (h K h1 h2)⟩
    let _ := TopologicalSpace.vietoris G
    obtain ⟨O', hO', rfl⟩ := NonemptyCompacts.isEmbedding_coe.isInducing.isOpen_iff.1 hO
    obtain ⟨U, hU, h⟩ := hgen O' ⟨O', hO', hHO, Subset.rfl⟩
    exact ⟨U, hU, fun K hK => hN'N (hON' (h K hK.1 hK.2))⟩
  · rintro ⟨U, hU, hUN⟩
    refine Filter.mem_of_superset ?_ hUN
    -- `K ⊆ int(U) H` is an open condition
    have h1 : {K : SubgroupSpace G | (K : Set G) ⊆ U * H} ∈ 𝓝 H := by
      have ho : IsOpen (interior U * (H : Set G)) := isOpen_interior.mul_right
      have hsub : (H : Set G) ⊆ interior U * H := fun h hh =>
        ⟨1, mem_interior_iff_mem_nhds.2 hU, h, hh, one_mul h⟩
      refine Filter.mem_of_superset (((NonemptyCompacts.isOpen_subsets_of_isOpen ho).preimage
        continuous_toNonemptyCompacts).mem_nhds hsub) fun K hK => ?_
      exact Subset.trans hK (mul_subset_mul_right interior_subset)
    -- `H ⊆ U K` holds as soon as `K` meets the finitely many members of a fine open cover of `H`
    have h2 : {K : SubgroupSpace G | (H : Set G) ⊆ U * K} ∈ 𝓝 H := by
      obtain ⟨V, hV, hV1, hVU⟩ := exists_isOpen_mul_inv_mem hU
      obtain ⟨t, htH, htc⟩ := H.isClosed.isCompact.elim_nhds_subcover (fun h => (· * h⁻¹) ⁻¹' V)
        fun h _ => (hV.preimage (continuous_mul_const _)).mem_nhds (by simpa using hV1)
      have : ∀ᶠ K : SubgroupSpace G in 𝓝 H, ∀ h ∈ t,
          ((K : Set G) ∩ (· * h⁻¹) ⁻¹' V).Nonempty := by
        refine (eventually_all_finset t).2 fun h hh => ?_
        exact ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
          (hV.preimage (continuous_mul_const _))).preimage
            continuous_toNonemptyCompacts).mem_nhds ⟨h, htH h hh, by simpa using hV1⟩
      filter_upwards [this] with K hK x hx
      obtain ⟨h, hh, hxh⟩ := mem_iUnion₂.1 (htc hx)
      obtain ⟨k, hk, hkh⟩ := hK h hh
      refine ⟨x * k⁻¹, ?_, k, hk, by simp⟩
      have := hVU _ hxh _ hkh
      simpa [mul_assoc] using this
    exact inter_mem h1 h2

/-- **Convergence of closed subgroups**: `K i → H` in `S(G)` exactly when, for every neighborhood
`U` of `1`, `K i ⊆ U H` and `H ⊆ U K i` for all large `i`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {K : ι → SubgroupSpace G} {H : SubgroupSpace G} :
    Tendsto K l (𝓝 H) ↔ ∀ U ∈ 𝓝 (1 : G),
      ∀ᶠ i in l, (K i : Set G) ⊆ U * H ∧ (H : Set G) ⊆ U * K i :=
  (hasBasis_nhds H).tendsto_right_iff

/-- **Convergence to `G`**: `K i → G` in `S(G)` exactly when, for every neighborhood `U` of `1`,
`U K i = G` for all large `i`. -/
theorem tendsto_top_iff {ι : Type*} {l : Filter ι} {K : ι → SubgroupSpace G} :
    Tendsto K l (𝓝 ⊤) ↔ ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, U * (K i : Set G) = univ := by
  rw [tendsto_iff]
  refine forall₂_congr fun U hU => eventually_congr (Eventually.of_forall fun i => ?_)
  rw [coe_top, univ_subset_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun x _ => ?_, h⟩⟩
  exact ⟨1, mem_of_mem_nhds hU, x, mem_univ _, one_mul x⟩

/-- `K i → G` in `S(G)` exactly when every nonempty open subset of `G` meets `K i` for all large
`i`. -/
theorem tendsto_top_iff_inter_nonempty {ι : Type*} {l : Filter ι} {K : ι → SubgroupSpace G} :
    Tendsto K l (𝓝 ⊤) ↔
      ∀ W : Set G, IsOpen W → W.Nonempty → ∀ᶠ i in l, ((K i : Set G) ∩ W).Nonempty := by
  constructor
  · intro h W hW hne
    refine h (((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hW).preimage
      continuous_toNonemptyCompacts).mem_nhds ?_)
    change ((⊤ : SubgroupSpace G) : Set G) ∩ W |>.Nonempty
    rwa [coe_top, univ_inter]
  · intro h
    rw [tendsto_top_iff]
    intro U hU
    obtain ⟨V, hV, hV1, hVU⟩ := exists_isOpen_mul_inv_mem hU
    obtain ⟨t, -, htc⟩ := isCompact_univ.elim_nhds_subcover (fun h : G => (· * h⁻¹) ⁻¹' V)
      fun h _ => (hV.preimage (continuous_mul_const _)).mem_nhds (by simpa using hV1)
    have := (eventually_all_finset t).2 fun g _ => h ((· * g⁻¹) ⁻¹' V)
      (hV.preimage (continuous_mul_const _)) ⟨g, by simpa using hV1⟩
    filter_upwards [this] with i hi
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 (htc (mem_univ x))
    obtain ⟨k, hk, hkg⟩ := hi g hg
    refine ⟨x * k⁻¹, ?_, k, hk, by simp⟩
    have := hVU _ hxg _ hkg
    simpa [mul_assoc] using this

end Compact

/-! ### Hausdorff metrics -/

section Metric

variable {G : Type*} [Group G] [MetricSpace G] [CompactSpace G]

/-- **The topology of `S(G)` is the topology of the Hausdorff metric**, for every metric on the
compact group `G` that defines its topology: `K i → H` in `S(G)` exactly when the Hausdorff
distances of `K i` and `H` converge to `0`. In particular this condition does not depend on the
metric. -/
theorem tendsto_iff_hausdorffDist {ι : Type*} {l : Filter ι} {K : ι → SubgroupSpace G}
    {H : SubgroupSpace G} :
    Tendsto K l (𝓝 H) ↔
      Tendsto (fun i => Metric.hausdorffDist (K i : Set G) H) l (𝓝 0) := by
  rw [isEmbedding_toNonemptyCompacts.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
  rfl

end Metric

end SubgroupSpace

end TopComb
