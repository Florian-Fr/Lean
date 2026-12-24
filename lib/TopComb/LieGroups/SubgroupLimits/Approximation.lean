module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Order.Filter.SmallSets
public import TopComb.TransformationGroups.OrbitStructure

/-!
# Subgroups that are close to the whole group

Let `G` be a topological group. A subgroup `H` is close to `G` if `U H = G` for a small
neighbourhood `U` of `1`. For a compact group `G`, subgroups `H i` converge to `G` in the space of
closed subgroups exactly when, for every neighbourhood `U` of `1`, one has `U (H i) = G` for all
large `i`. The statements here are about one subgroup and all sufficiently small `U`, and do not use
the space of subgroups.

* `eventually_forall_inter_nonempty_of_mul_eq_univ`: if `U H = G` and `U` is small, then `H` meets a
  given nonempty open set;
* `eventually_forall_map_conj_mul_ne_univ`: for a proper closed subgroup `N` of a compact group and
  all small `U`, no conjugate `N'` of `N` satisfies `U N' = G`;
* `eventually_forall_mem_of_forall_mem_of_mul_eq_univ`: if a continuous function of two variables
  maps `H × H` to a closed set `C` and `U H = G` for a small `U`, then it maps `G × G` to `C`;
* `mul_comap_eq_univ`: subgroups of a quotient group `G/L` and their preimages in `G`.
-/

@[expose] public section

open Set Topology Filter Pointwise

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `W` be a nonempty open subset of a topological group `G`. For all sufficiently small
neighbourhoods `U` of `1`, every subgroup `H` with `U H = G` meets `W`. -/
theorem eventually_forall_inter_nonempty_of_mul_eq_univ {W : Set G} (hW : IsOpen W)
    (hne : W.Nonempty) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ H : Subgroup G, U * (H : Set G) = univ →
      ((H : Set G) ∩ W).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have h1 : {u : G | u⁻¹ * x ∈ W} ∈ 𝓝 (1 : G) :=
    (hW.preimage (by fun_prop)).mem_nhds (by simpa using hx)
  filter_upwards [eventually_smallSets.2 ⟨_, h1, fun _ h => h⟩] with U hU H hH
  obtain ⟨u, hu, h, hh, hx'⟩ := (hH ▸ mem_univ x : x ∈ U * (H : Set G))
  refine ⟨h, hh, ?_⟩
  have : u⁻¹ * x ∈ W := hU hu
  rwa [← hx', inv_mul_cancel_left] at this

/-- Let `f` be a continuous function of two variables on a topological group `G` and `C` a closed
set. If `f` does not map `G × G` to `C`, then for all sufficiently small neighbourhoods `U` of `1`
it does not map `H × H` to `C` for any subgroup `H` with `U H = G`. -/
theorem eventually_forall_mem_of_forall_mem_of_mul_eq_univ {X : Type*} [TopologicalSpace X]
    {f : G × G → X} (hf : Continuous f) {C : Set X} (hC : IsClosed C) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ H : Subgroup G, U * (H : Set G) = univ →
      (∀ x ∈ H, ∀ y ∈ H, f (x, y) ∈ C) → ∀ x y, f (x, y) ∈ C := by
  by_cases h : ∀ x y, f (x, y) ∈ C
  · exact Eventually.of_forall fun _ _ _ _ => h
  push Not at h
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ :=
    isOpen_prod_iff.1 (hC.isOpen_compl.preimage hf) x y hxy
  filter_upwards [eventually_forall_inter_nonempty_of_mul_eq_univ hV ⟨x, hxV⟩,
    eventually_forall_inter_nonempty_of_mul_eq_univ hW ⟨y, hyW⟩] with U h1 h2 H hH hHC
  obtain ⟨a, ha, haV⟩ := h1 H hH
  obtain ⟨b, hb, hbW⟩ := h2 H hH
  exact absurd (hHC a ha b hb) (hVW (mk_mem_prod haV hbW))

/-- Every neighbourhood of `1` in a compact group contains a neighbourhood of `1` all of whose
conjugates lie in the given one. -/
theorem eventually_forall_conj_mem [CompactSpace G] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ g : G, g * u * g⁻¹ ∈ V := by
  have h : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ (univ : Set G), g * u * g⁻¹ ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ?_
    have hc : Continuous fun z : G × G => z.2 * z.1 * z.2⁻¹ := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hV)
  filter_upwards [h] with u hu g using hu g (mem_univ g)

/-- Let `N` be a proper closed subgroup of a compact group `G`. For all sufficiently small
neighbourhoods `U` of `1`, no conjugate `N'` of `N` satisfies `U N' = G`. -/
theorem eventually_forall_map_conj_mul_ne_univ [CompactSpace G] {N : Subgroup G}
    (hN : IsClosed (N : Set G)) (hne : N ≠ ⊤) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ g : G,
      U * (N.map (MulAut.conj g).toMonoidHom : Set G) ≠ univ := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
    by_contra h
    push Not at h
    exact hne ((Subgroup.eq_top_iff' N).2 h)
  have h1 : {u : G | u⁻¹ * x ∉ N} ∈ 𝓝 (1 : G) :=
    (hN.isOpen_compl.preimage (f := fun u : G => u⁻¹ * x) (by fun_prop)).mem_nhds
      (by simpa using hx)
  filter_upwards [eventually_smallSets.2 ⟨_, eventually_forall_conj_mem h1, fun _ h => h⟩]
    with U hU g hg
  obtain ⟨u, hu, _, ⟨n, hn, rfl⟩, h⟩ :=
    (hg ▸ mem_univ (g * x * g⁻¹) : g * x * g⁻¹ ∈ U * (N.map (MulAut.conj g).toMonoidHom : Set G))
  refine (hU hu : ∀ g : G, (g * u * g⁻¹)⁻¹ * x ∉ N) g⁻¹ ?_
  have h2 : g * x * g⁻¹ = u * (g * n * g⁻¹) := h.symm
  have h3 : x = g⁻¹ * u * g * n := by
    calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
      _ = g⁻¹ * u * g * n := by rw [h2]; group
  have h4 : (g⁻¹ * u * g⁻¹⁻¹)⁻¹ * x = n := by
    rw [h3]
    group
  rwa [h4]

/-- Let `𝒦` be a set of closed subgroups of a compact group `G` with finitely many conjugacy
classes. For all sufficiently small neighbourhoods `U` of `1`, the only `K ∈ 𝒦` with `U K = G` is
`K = G`. -/
theorem eventually_forall_eq_top_of_finite_orbitType [CompactSpace G] {𝒦 : Set (Subgroup G)}
    (hcl : ∀ K ∈ 𝒦, IsClosed (K : Set G)) (hfin : (OrbitType.mk '' 𝒦).Finite) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ K ∈ 𝒦, U * (K : Set G) = univ → K = ⊤ := by
  have h1 : ∀ c ∈ OrbitType.mk '' 𝒦, ∀ᶠ U in (𝓝 (1 : G)).smallSets,
      ∀ K ∈ 𝒦, OrbitType.mk K = c → U * (K : Set G) = univ → K = ⊤ := by
    rintro _ ⟨N, hN, rfl⟩
    by_cases hne : N = ⊤
    · refine Eventually.of_forall fun U K _ hKN _ => ?_
      obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.1 hKN.symm
      rw [hne]
      exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
    · filter_upwards [eventually_forall_map_conj_mul_ne_univ (hcl N hN) hne] with U hU K _ hKN hK
      obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.1 hKN.symm
      exact absurd hK (hU g)
  filter_upwards [(eventually_all_finite hfin).2 h1] with U hU K hK
  exact hU _ ⟨K, hK, rfl⟩ K hK rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- If `U H = G` for a subset `U` of a subgroup `L ≤ H`, then `H = G`. -/
theorem eq_top_of_mul_eq_univ_of_subset {U : Set G} {H L : Subgroup G} (hU : U ⊆ L) (hLH : L ≤ H)
    (h : U * (H : Set G) = univ) : H = ⊤ := by
  refine (Subgroup.eq_top_iff' H).2 fun x => ?_
  obtain ⟨u, hu, y, hy, rfl⟩ := (h ▸ mem_univ x : x ∈ U * (H : Set G))
  exact H.mul_mem (hLH (hU hu)) hy

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Let `L` be a normal subgroup of `G`, `F` a subgroup of `G/L` and `H` its preimage in `G`. If
`V F = G/L` and `V` is contained in the image of `U`, then `U H = G`. -/
theorem mul_comap_eq_univ {L : Subgroup G} [L.Normal] {F : Subgroup (G ⧸ L)} {U : Set G}
    {V : Set (G ⧸ L)} (hVU : V ⊆ QuotientGroup.mk' L '' U)
    (h : V * (F : Set (G ⧸ L)) = univ) :
    U * (F.comap (QuotientGroup.mk' L) : Set G) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨v, hv, f, hf, hx⟩ := (h ▸ mem_univ (QuotientGroup.mk' L x) :
    QuotientGroup.mk' L x ∈ V * (F : Set (G ⧸ L)))
  obtain ⟨u, hu, rfl⟩ := hVU hv
  refine ⟨u, hu, u⁻¹ * x, ?_, mul_inv_cancel_left u x⟩
  have h2 : QuotientGroup.mk' L (u⁻¹ * x) = f := by
    rw [map_mul, map_inv, ← hx, inv_mul_cancel_left]
  change QuotientGroup.mk' L (u⁻¹ * x) ∈ F
  rwa [h2]

/-- **Lifting approximations from a quotient group.** Let `L` be a normal subgroup of `G`. If for
every neighbourhood `V` of `1` in `G/L` there is a proper closed subgroup `F` with `V F = G/L`, then
for every neighbourhood `U` of `1` in `G` there is a proper closed subgroup `H ≥ L` with
`U H = G`. -/
theorem exists_proper_isClosed_mul_eq_univ_of_quotient {L : Subgroup G} [L.Normal]
    (h : ∀ V ∈ 𝓝 (1 : G ⧸ L), ∃ F : Subgroup (G ⧸ L), IsClosed (F : Set (G ⧸ L)) ∧ F ≠ ⊤ ∧
      V * (F : Set (G ⧸ L)) = univ) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ H ≠ ⊤ ∧ L ≤ H ∧ U * (H : Set G) = univ := by
  have h1 : QuotientGroup.mk' L '' U ∈ 𝓝 (1 : G ⧸ L) := by
    have := QuotientGroup.isOpenMap_coe (N := L).image_mem_nhds hU
    simpa using this
  obtain ⟨F, hF, hne, hVF⟩ := h _ h1
  refine ⟨F.comap (QuotientGroup.mk' L), hF.preimage QuotientGroup.continuous_mk, fun htop => ?_,
    fun x hx => ?_, mul_comap_eq_univ subset_rfl hVF⟩
  · apply hne
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective L) F, htop]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective L)
  · change QuotientGroup.mk' L x ∈ F
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact F.one_mem

end TopComb
