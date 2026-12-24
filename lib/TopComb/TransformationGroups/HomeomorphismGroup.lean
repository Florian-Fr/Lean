module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Regular
public import TopComb.TransformationGroups.EquivariantHomeomorphGroup
public import TopComb.TransformationGroups.MappingSpaces

/-!
# The homeomorphism group of a locally compact, locally connected space

The group `Homeo(X)` of self-homeomorphisms of a space `X` carries the compact-open topology, the
topology induced by the inclusion `Homeo(X) → C(X, X)`. The library has this topology on the type
`TopComb.CompactOpenHomeo X` and, as a scoped instance, on `X ≃ₜ X`; the two topologies are equal
(`TopComb.CompactOpenHomeo.topology_eq`).

* `TopComb.CompactOpenHomeo.continuous_inv_of_locallyConnected`: for a locally compact, locally
  connected Hausdorff space `X`, the map `f ↦ f⁻¹` is continuous. With the continuity of the
  composition, `Homeo(X)` is a topological group.
* The topological group `Homeo(X)` acts continuously on a locally compact space `X`.

## The proof

Let `f₀` be a homeomorphism and let `f₀⁻¹(y) ∈ U` with `U` open. Choose an open neighbourhood `C`
of `x = f₀⁻¹(y)` with compact closure in `U`, a closed neighbourhood `F` of `y` in `f₀(C)`, and a
connected open neighbourhood `V` of `y` in `F`. If `f` maps the compact boundary of `C` into the
complement of `F`, and `f(x) ∈ V`, then the connected set `f⁻¹(V)` contains the point `x` of `C` and
does not meet the boundary of `C`. So `f⁻¹(V) ⊆ C ⊆ U`. These conditions define a neighbourhood of
`f₀`, and finitely many of the sets `V` cover a given compact set.

## References

* R. Arens, *Topologies for homeomorphism groups*, Amer. J. Math. 68 (1946), 593–610.
* N. Bourbaki, *Topologie générale*, Chapter X, §3, Exercise 17.
* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Proposition I.(1.24), p. 8.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb

namespace CompactOpenHomeo

variable {X : Type*} [TopologicalSpace X]

/-- The topology of `Homeo(X)` is the compact-open topology: the sets `{f | f(K) ⊆ U}`, for `K`
compact and `U` open, are a subbasis. -/
theorem topology_eq_generateFrom :
    (inferInstance : TopologicalSpace (CompactOpenHomeo X)) = TopologicalSpace.generateFrom
      {S | ∃ K : Set X, IsCompact K ∧ ∃ U : Set X, IsOpen U ∧
        S = {f : CompactOpenHomeo X | MapsTo f.toHomeomorph K U}} := by
  refine (congrArg (TopologicalSpace.induced toContinuousMap)
    ContinuousMap.compactOpen_eq).trans (induced_generateFrom_eq.trans ?_)
  congr 1
  ext S
  simp only [mem_image, mem_image2, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨K, hK, U, hU, rfl⟩, rfl⟩
    exact ⟨K, hK, U, hU, rfl⟩
  · rintro ⟨K, hK, U, hU, rfl⟩
    exact ⟨_, ⟨K, hK, U, hU, rfl⟩, rfl⟩

/-- The topology of `CompactOpenHomeo X` is the scoped compact-open topology of `X ≃ₜ X`. -/
theorem topology_eq :
    (inferInstance : TopologicalSpace (CompactOpenHomeo X)) = (homeomorphCompactOpen (X := X)) :=
  rfl

/-- For compact `K` and open `U`, the homeomorphisms `f` with `f(K) ⊆ U` are an open set. -/
theorem isOpen_setOfPred_mapsTo {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {f : CompactOpenHomeo X | MapsTo f.toHomeomorph K U} :=
  isOpen_induced (f := toContinuousMap) (ContinuousMap.isOpen_setOfPred_mapsTo hK hU)

/-- **The local step**: let `X` be a locally compact, locally connected Hausdorff space, `f₀` a
homeomorphism and `U` an open set with `f₀⁻¹(y) ∈ U`. There is a neighbourhood `W` of `y` such that
`f⁻¹(W) ⊆ U` for all homeomorphisms `f` near `f₀`. -/
theorem exists_mem_nhds_eventually_mapsTo_inv [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [T2Space X] (f₀ : CompactOpenHomeo X) {U : Set X} (hU : IsOpen U) {y : X}
    (hy : f₀⁻¹.toHomeomorph y ∈ U) :
    ∃ W ∈ 𝓝 y, ∀ᶠ f in 𝓝 f₀, MapsTo f⁻¹.toHomeomorph W U := by
  set x : X := f₀⁻¹.toHomeomorph y with hx
  have hxy : f₀.toHomeomorph x = y := f₀.toHomeomorph.apply_symm_apply y
  obtain ⟨C, hC, hxC, hCU, hCc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.2 hy)
  have hCy : f₀.toHomeomorph '' C ∈ 𝓝 y :=
    (f₀.toHomeomorph.isOpenMap C hC).mem_nhds ⟨x, hxC rfl, hxy⟩
  obtain ⟨F, hFy, hF, hFC⟩ := exists_mem_nhds_isClosed_subset hCy
  obtain ⟨V, hVF, hV, hyV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y F hFy
  have hB : IsCompact (frontier C) := hCc.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  refine ⟨V, hV.mem_nhds hyV, ?_⟩
  have h1 : MapsTo f₀.toHomeomorph (frontier C) Fᶜ := by
    intro b hb hbF
    obtain ⟨c, hc, hcb⟩ := hFC hbF
    rw [f₀.toHomeomorph.injective hcb] at hc
    exact (hC.frontier_eq ▸ hb).2 hc
  filter_upwards [(isOpen_setOfPred_mapsTo hB hF.isOpen_compl).mem_nhds h1,
    (isOpen_setOfPred_mapsTo (isCompact_singleton (x := x)) hV).mem_nhds
      (mapsTo_singleton.2 (hxy.symm ▸ hyV))] with f hf hfx
  have hconn : IsPreconnected (f.toHomeomorph ⁻¹' V) :=
    f.toHomeomorph.isPreconnected_preimage.2 hVc.isPreconnected
  have hsub : f.toHomeomorph ⁻¹' V ⊆ C := by
    refine IsPreconnected.subset_left_of_subset_union hC isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun b hb ↦ ?_) ⟨x, hfx rfl, hxC rfl⟩ hconn
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff] at h
    exact hf (hC.frontier_eq ▸ ⟨h.2, h.1⟩) (hVF hb)
  intro z hz
  exact hCU (subset_closure (hsub (show f.toHomeomorph (f.toHomeomorph.symm z) ∈ V by
    rwa [Homeomorph.apply_symm_apply])))

/-- **Inversion is continuous** on `Homeo(X)` in the compact-open topology for a locally compact,
locally connected Hausdorff space `X` (Arens; tom Dieck, *Transformation Groups*,
Proposition I.(1.24), p. 8). -/
theorem continuous_inv_of_locallyConnected [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [T2Space X] : Continuous fun f : CompactOpenHomeo X => f⁻¹ := by
  rw [isInducing_toContinuousMap.continuous_iff, ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  refine isOpen_iff_eventually.2 fun f₀ hf₀ ↦ ?_
  refine hK.induction_on (p := fun S ↦ ∀ᶠ f : CompactOpenHomeo X in 𝓝 f₀,
      MapsTo f⁻¹.toHomeomorph S U)
    (Eventually.of_forall fun _ ↦ mapsTo_empty _ _)
    (fun _ _ hst ht ↦ ht.mono fun _ hf ↦ hf.mono_left hst)
    (fun _ _ hs ht ↦ by filter_upwards [hs, ht] with f h h' using h.union h') fun y hy ↦ ?_
  obtain ⟨W, hW, h⟩ := exists_mem_nhds_eventually_mapsTo_inv f₀ hU (hf₀ hy)
  exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩

/-- **`Homeo(X)` is a topological group** in the compact-open topology for a locally compact,
locally connected Hausdorff space `X` (Arens; tom Dieck, *Transformation Groups*,
Proposition I.(1.24), p. 8). -/
instance isTopologicalGroup_of_locallyConnected [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [T2Space X] : IsTopologicalGroup (CompactOpenHomeo X) where
  continuous_mul := continuous_mul
  continuous_inv := continuous_inv_of_locallyConnected

/-- The action `f • x = f(x)` of `Homeo(X)` on `X`. -/
instance : MulAction (CompactOpenHomeo X) X := inferInstanceAs (MulAction (X ≃ₜ X) X)

/-- The action of `Homeo(X)` on `X` is the evaluation. -/
@[simp]
theorem smul_def (f : CompactOpenHomeo X) (x : X) : f • x = f.toHomeomorph x := rfl

/-- **The action `Homeo(X) × X → X` is continuous** for a locally compact space `X`. -/
instance [LocallyCompactSpace X] : ContinuousSMul (CompactOpenHomeo X) X := ⟨continuous_eval⟩

/-- For a topological group `G` and a locally compact space `X`, a homomorphism `φ` from `G` to
`Homeo(X)` is continuous if and only if the action `G × X → X`, `(g, x) ↦ φ(g)(x)`, is
continuous. -/
theorem continuous_monoidHom_iff [LocallyCompactSpace X] {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* CompactOpenHomeo X) :
    Continuous φ ↔ Continuous fun p : G × X ↦ (φ p.1).toHomeomorph p.2 := by
  refine ⟨fun h ↦ continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd),
    fun h ↦ isInducing_toContinuousMap.continuous_iff.2 ?_⟩
  exact (ContinuousMap.curry ⟨_, h⟩).continuous.congr fun g ↦ by ext x; rfl

end CompactOpenHomeo

section Homeomorph

open scoped CompactOpenHomeomorph

variable {X : Type*} [TopologicalSpace X]

/-- The group `X ≃ₜ X` with the compact-open topology is a topological group for a locally compact,
locally connected Hausdorff space `X`. -/
instance isTopologicalGroup_homeomorph_of_locallyConnected [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [T2Space X] : IsTopologicalGroup (X ≃ₜ X) :=
  inferInstanceAs (IsTopologicalGroup (CompactOpenHomeo X))

end Homeomorph

end TopComb
