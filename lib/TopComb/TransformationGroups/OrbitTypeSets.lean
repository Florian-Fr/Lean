module

public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.ParacompactOrbit
public import PaperLib.Topology.Dimension.TotallyNormal
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Points of a given orbit type and orbit spaces of invariant subspaces

Point-set facts used in Section II.9 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 106–109.

Bredon orders orbit types by `type(G/K) ≤ type(G/H)` when there is an equivariant map
`G/H → G/K`, that is, when `H` is conjugate to a subgroup of `K`. On `OrbitType G` (PaperLib) the
order is subconjugacy of the subgroups, so the book's `type G(x) ≤ type G/H` is
`OrbitType.mk H ≤ orbitTypeOf G x`.

* `pointsOfType G H`, `pointsOfTypeLT G H`, `pointsOfTypeLE G H`: the sets of points `x` with
  `type G(x) = type G/H` (the set `X_(H)` of p. 107), `type G(x) < type G/H` and
  `type G(x) ≤ type G/H`;
* `isClosed_pointsOfTypeLE`: `{x : type G(x) ≤ type G/H} = G(X^H)` is closed for compact `G`;
* `isClosed_pointsOfTypeLT`: for a compact Lie group acting on a completely regular Hausdorff
  space, `{x : type G(x) < type G/H}` is closed (its complement is open by Corollary II.5.5);
* `pointsOfType_eq_diff`: `X_(H) = {type ≤ G/H} \ {type < G/H}` for closed `H`;
* `isEmbedding_orbitSpaceMap_subtype`: for an invariant subspace `S ⊆ X`, `S/G → X/G` is an
  embedding; hence `S/G` is metrizable with `dim S/G ≤ n` when `X/G` is metrizable with
  `dim X/G ≤ n` (Dowker's theorem), and `S` is paracompact for compact `G`;
* `metrizableSpace_orbitRel_quotient_of_metrizableSpace`: the orbit space of a metrizable space
  under a compact group is metrizable (orbits in the Hausdorff metric).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Filter TopologicalSpace Pointwise

namespace TopComb

/-! ### Orbit types -/

section OrbitTypes

variable {G : Type*} [Group G]

/-- `type(G/K) ≤ type(G/H)` in the book's order, `OrbitType.mk H ≤ OrbitType.mk K`, means that
`H` is conjugate to a subgroup of `K`. -/
theorem orbitType_mk_le_mk_iff {H K : Subgroup G} :
    OrbitType.mk H ≤ OrbitType.mk K ↔ ∃ a : G, H.map (MulAut.conj a).toMonoidHom ≤ K := by
  rw [OrbitType.mk_le_mk_iff]
  simp only [Subgroup.pointwise_smul_def]
  rfl

/-- `H ≤ K` gives `OrbitType.mk H ≤ OrbitType.mk K`. -/
theorem orbitType_mk_mono {H K : Subgroup G} (h : H ≤ K) : OrbitType.mk H ≤ OrbitType.mk K :=
  orbitType_mk_le_mk_iff.2 ⟨1, fun x ⟨y, hy, hxy⟩ => by
    rw [← hxy]
    simpa using h hy⟩

theorem map_conj_map_conj (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

theorem isClosed_map_conj [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (a : G) :
    IsClosed (H.map (MulAut.conj a).toMonoidHom : Set G) := by
  rw [Subgroup.coe_map]
  let e : G ≃ₜ G := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  have : ⇑(MulAut.conj a).toMonoidHom = ⇑e := by
    ext g
    rfl
  rw [this]
  exact e.isClosedMap _ hH

/-- **Antisymmetry of the order of orbit types** for closed subgroups of a compact group:
subgroups conjugate to subgroups of each other are conjugate (Proposition 0.1.9 of Bredon,
*Introduction to Compact Transformation Groups*). -/
theorem orbitType_mk_eq_of_le_of_le [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hHK : OrbitType.mk H ≤ OrbitType.mk K)
    (hKH : OrbitType.mk K ≤ OrbitType.mk H) : OrbitType.mk H = OrbitType.mk K := by
  obtain ⟨a, ha⟩ := orbitType_mk_le_mk_iff.1 hHK
  obtain ⟨b, hb⟩ := orbitType_mk_le_mk_iff.1 hKH
  have hle : H.map (MulAut.conj (b * a)).toMonoidHom ≤ H := by
    rw [← map_conj_map_conj]
    exact (Subgroup.map_mono ha).trans hb
  have heq := eq_of_le_of_map_conj_eq (isClosed_map_conj hH (b * a)) hle rfl
  have hKb : K.map (MulAut.conj b).toMonoidHom = H := by
    refine le_antisymm hb ?_
    calc H = H.map (MulAut.conj (b * a)).toMonoidHom := heq
      _ = (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom :=
        (map_conj_map_conj H a b).symm
      _ ≤ K.map (MulAut.conj b).toMonoidHom := Subgroup.map_mono ha
  exact (orbitType_mk_eq_mk_iff.2 ⟨b, hKb⟩).symm

end OrbitTypes

section PointsOfType

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

/-- **Points of type `G/H`**: the set `X_(H)` of points `x` whose orbit has type `G/H`, that is,
`G_x` is conjugate to `H` (Bredon, *Introduction to Compact Transformation Groups*, Section II.9
(p. 107)). -/
def pointsOfType : Set X := {x | orbitTypeOf G x = OrbitType.mk H}

/-- **Points of type less than `G/H`**: `type G(x) < type G/H` in the book's order, that is,
`OrbitType.mk H < orbitTypeOf G x`: `H` is conjugate to a subgroup of `G_x`, and `G_x` is not
conjugate to a subgroup of `H`. -/
def pointsOfTypeLT : Set X := {x | OrbitType.mk H < orbitTypeOf G x}

/-- **Points of type at most `G/H`**: `type G(x) ≤ type G/H` in the book's order, that is, `H` is
conjugate to a subgroup of `G_x`. -/
def pointsOfTypeLE : Set X := {x | OrbitType.mk H ≤ orbitTypeOf G x}

variable {G H}

/-- The orbit of `x` has type `G/H` in the sense of `orbitTypeOf` exactly when it is an orbit of
type `G/H` in the sense of `IsOrbitOfType`. -/
theorem orbitTypeOf_eq_mk_iff_isOrbitOfType {x : X} :
    orbitTypeOf G x = OrbitType.mk H ↔ IsOrbitOfType (orbit G x) H := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
    refine ⟨x, rfl, a⁻¹, ?_⟩
    rw [← ha, map_conj_map_conj, inv_mul_cancel, map_one]
    exact (Subgroup.map_id _).symm
  · rintro ⟨y, hxy, g, hg⟩
    obtain ⟨b, rfl⟩ := orbit_eq_iff.1 hxy.symm
    rw [← orbitTypeOf_smul G b x]
    change OrbitType.mk (stabilizer G (b • x)) = _
    rw [hg]
    exact (orbitType_mk_eq_mk_iff.2 ⟨g, rfl⟩).symm

theorem smul_mem_pointsOfType (g : G) {x : X} (hx : x ∈ pointsOfType G H) :
    g • x ∈ pointsOfType G H := by
  show orbitTypeOf G (g • x) = OrbitType.mk H
  rw [orbitTypeOf_smul]
  exact hx

theorem smul_mem_pointsOfTypeLT (g : G) {x : X} (hx : x ∈ pointsOfTypeLT G H) :
    g • x ∈ pointsOfTypeLT G H := by
  show OrbitType.mk H < orbitTypeOf G (g • x)
  rw [orbitTypeOf_smul]
  exact hx

theorem smul_mem_pointsOfTypeLE (g : G) {x : X} (hx : x ∈ pointsOfTypeLE G H) :
    g • x ∈ pointsOfTypeLE G H := by
  show OrbitType.mk H ≤ orbitTypeOf G (g • x)
  rw [orbitTypeOf_smul]
  exact hx

/-- `type G(x) ≤ type G/H` exactly when some point `g x` of the orbit is fixed by `H`. -/
theorem mem_pointsOfTypeLE_iff {x : X} :
    x ∈ pointsOfTypeLE G H ↔ ∃ g : G, H ≤ stabilizer G (g • x) := by
  change OrbitType.mk H ≤ OrbitType.mk (stabilizer G x) ↔ _
  rw [orbitType_mk_le_mk_iff]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a⁻¹, fun k hk => ?_⟩
    have hx : (a * k * a⁻¹) • x = x := h ⟨k, hk, rfl⟩
    rw [mem_stabilizer_iff]
    calc k • a⁻¹ • x = a⁻¹ • (a * k * a⁻¹) • x := by
          rw [smul_smul, smul_smul]
          congr 1
          group
      _ = a⁻¹ • x := by rw [hx]
  · rintro ⟨g, h⟩
    refine ⟨g⁻¹, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k • g • x = g • x := h hk
    rw [mem_stabilizer_iff]
    change (g⁻¹ * k * g⁻¹⁻¹) • x = x
    rw [inv_inv, mul_smul, mul_smul, hk', inv_smul_smul]

theorem pointsOfType_subset_pointsOfTypeLE : pointsOfType G H ⊆ (pointsOfTypeLE G H : Set X) :=
  fun x hx => by
    show OrbitType.mk H ≤ orbitTypeOf G x
    rw [show orbitTypeOf G x = OrbitType.mk H from hx]

theorem disjoint_pointsOfType_pointsOfTypeLT :
    Disjoint (pointsOfType G H : Set X) (pointsOfTypeLT G H) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx, hx'⟩
  change OrbitType.mk H < orbitTypeOf G x at hx'
  rw [show orbitTypeOf G x = OrbitType.mk H from hx] at hx'
  exact lt_irrefl _ hx'

/-- **`X_(H)` as a difference.** For a closed subgroup `H` of a compact group, the points of type
`G/H` are the points of type at most `G/H` that are not of type less than `G/H`. -/
theorem pointsOfType_eq_diff [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hH : IsClosed (H : Set G)) :
    (pointsOfType G H : Set X) = pointsOfTypeLE G H \ pointsOfTypeLT G H := by
  ext x
  refine ⟨fun hx => ⟨pointsOfType_subset_pointsOfTypeLE hx,
    fun hx' => Set.disjoint_iff.1 disjoint_pointsOfType_pointsOfTypeLT ⟨hx, hx'⟩⟩,
    fun ⟨hle, hlt⟩ => ?_⟩
  change OrbitType.mk H ≤ orbitTypeOf G x at hle
  change ¬ OrbitType.mk H < orbitTypeOf G x at hlt
  have hge : orbitTypeOf G x ≤ OrbitType.mk H := by
    by_contra h
    exact hlt (lt_of_le_not_ge hle h)
  exact (orbitType_mk_eq_of_le_of_le hH hle hge).symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- **The points of type at most `G/H` form a closed set** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter I, Exercise 4, as used on p. 107): for compact `G` it is the
saturation `G(X^H)` of the closed set `X^H`. -/
theorem isClosed_pointsOfTypeLE [CompactSpace G] [T2Space X] :
    IsClosed (pointsOfTypeLE G H : Set X) := by
  let F : Set X := {y | H ≤ stabilizer G y}
  have hF : IsClosed F := by
    have : F = ⋂ h : H, {y | (h : G) • y = y} := by
      ext y
      simp only [F, mem_iInter, mem_ofPred_eq]
      exact ⟨fun hy h => hy h.2, fun hy h hh => hy ⟨h, hh⟩⟩
    rw [this]
    exact isClosed_iInter fun h => isClosed_eq (continuous_const_smul _) continuous_id
  have : (pointsOfTypeLE G H : Set X) = (univ : Set G) • F := by
    ext x
    rw [mem_pointsOfTypeLE_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, mem_univ _, g • x, hg, inv_smul_smul g x⟩
    · rintro ⟨g, -, y, hy, rfl⟩
      exact ⟨g⁻¹, by rwa [inv_smul_smul]⟩
  rw [this]
  exact isClosed_univ_smul_of_compactSpace hF

/-- **The points of type less than `G/H` form a closed set** (Bredon, *Introduction to Compact
Transformation Groups*, p. 107): for a compact Lie group acting on a completely regular Hausdorff
space, the complement is open by Corollary II.5.5. -/
theorem isClosed_pointsOfTypeLT [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace X] [T2Space X] : IsClosed (pointsOfTypeLT G H : Set X) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG x
  obtain ⟨N, hN, hxN, hNle⟩ := hS.exists_isOpen_conj_le
  refine ⟨N, fun y hy hyLT => hx ?_, hN, hxN (mem_orbit_self x)⟩
  obtain ⟨g, hg⟩ := hNle y hy
  have : orbitTypeOf G y ≤ orbitTypeOf G x := orbitType_mk_le_mk_iff.2 ⟨g, hg⟩
  exact lt_of_lt_of_le hyLT this

end PointsOfType

/-! ### Orbit spaces of invariant subspaces -/

section SubOrbit

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [ContinuousSMul G X] (S : SubMulAction G X)

/-- **The orbit space of an invariant subspace.** For an invariant subspace `S ⊆ X`, the induced
map `S/G → X/G` is an embedding (onto the image of `S` in `X/G`). -/
theorem isEmbedding_orbitSpaceMap_subtype :
    IsEmbedding (orbitSpaceMap ((↑) : S → X) fun g s => SubMulAction.val_smul g s) := by
  have hc : Continuous (orbitSpaceMap ((↑) : S → X) fun g s => SubMulAction.val_smul g s) :=
    continuous_orbitSpaceMap continuous_subtype_val _
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 hc) ?_⟩, ?_⟩
  · intro U hU
    have hU' : IsOpen (Quotient.mk (orbitRel G S) ⁻¹' U) := hU.preimage continuous_quot_mk
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU'
    refine isOpen_induced_iff.2 ⟨Quotient.mk (orbitRel G X) '' O,
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hO, ?_⟩
    ext q
    induction q using Quotient.inductionOn with
    | h s =>
      simp only [mem_preimage, orbitSpaceMap_mk, mem_image]
      constructor
      · rintro ⟨o, ho, he⟩
        obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact he)
        have : g • s ∈ Quotient.mk (orbitRel G S) ⁻¹' U := by
          rw [← hOU]
          change ((g • s : S) : X) ∈ O
          rw [SubMulAction.val_smul]
          rw [show g • (s : X) = o from hg]
          exact ho
        rw [mem_preimage, quotient_mk_orbitRel_smul] at this
        exact this
      · intro hs
        refine ⟨s, ?_, rfl⟩
        change s ∈ Subtype.val ⁻¹' O
        rw [hOU]
        exact hs
  · intro q q' h
    induction q using Quotient.inductionOn with
    | h s =>
      induction q' using Quotient.inductionOn with
      | h s' =>
        rw [orbitSpaceMap_mk, orbitSpaceMap_mk] at h
        obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact h)
        exact Quotient.sound (orbitRel_apply.2 ⟨g, Subtype.ext hg⟩)

/-- The orbit space of an invariant subspace of a `G`-space with metrizable orbit space is
metrizable. -/
theorem metrizableSpace_orbitRel_quotient_subtype [MetrizableSpace (orbitRel.Quotient G X)] :
    MetrizableSpace (orbitRel.Quotient G S) :=
  (isEmbedding_orbitSpaceMap_subtype S).metrizableSpace

/-- **Dimension of the orbit space of an invariant subspace** (Dowker's subspace theorem): if
`X/G` is metrizable with `dim X/G ≤ n`, then `dim S/G ≤ n`. -/
theorem hasCoveringDimLE_orbitRel_quotient_subtype [MetrizableSpace (orbitRel.Quotient G X)]
    {n : ℕ} (h : HasCoveringDimLE (orbitRel.Quotient G X) n) :
    HasCoveringDimLE (orbitRel.Quotient G S) n :=
  (isEmbedding_orbitSpaceMap_subtype S).hasCoveringDimLE h

/-- An invariant subspace of a `G`-space, `G` compact, with metrizable orbit space is
paracompact. -/
theorem paracompactSpace_subtype [IsTopologicalGroup G] [CompactSpace G]
    [MetrizableSpace (orbitRel.Quotient G X)] : ParacompactSpace S :=
  have := metrizableSpace_orbitRel_quotient_subtype S
  paracompactSpace_of_orbitRel_quotient (G := G)

/-- An invariant subspace of a Hausdorff `G`-space, `G` compact, with metrizable orbit space is
normal. -/
theorem normalSpace_subtype [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
    [MetrizableSpace (orbitRel.Quotient G X)] : NormalSpace S :=
  have := paracompactSpace_subtype S
  inferInstance

end SubOrbit

/-! ### Metrizable orbit spaces -/

/-- **Orbit spaces of metrizable spaces.** The orbit space of a metrizable space under a compact
group is metrizable: in a metric on `X`, `G(x) ↦` its orbit is an embedding of `X/G` into the
space of nonempty compact subsets of `X` with the Hausdorff metric. -/
theorem metrizableSpace_orbitRel_quotient_of_metrizableSpace {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [MetrizableSpace X] :
    MetrizableSpace (orbitRel.Quotient G X) := by
  let _ := metrizableSpaceMetric X
  have hcpt : ∀ x : X, IsCompact (orbit G x) := fun x =>
    isCompact_range (continuous_id.smul continuous_const)
  let o : X → TopologicalSpace.NonemptyCompacts X := fun x =>
    ⟨⟨orbit G x, hcpt x⟩, ⟨x, mem_orbit_self x⟩⟩
  have hdist : ∀ x y, dist (o x) (o y) = Metric.hausdorffDist (orbit G x) (orbit G y) :=
    fun x y => TopologicalSpace.NonemptyCompacts.dist_eq
  have hfin : ∀ x y, Metric.hausdorffEDist (orbit G x) (orbit G y) ≠ ⊤ := fun x y =>
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x, mem_orbit_self x⟩
      ⟨y, mem_orbit_self y⟩ (hcpt x).isBounded (hcpt y).isBounded
  have hinv : ∀ (x y : X), orbitRel G X x y → o x = o y := fun x y h => by
    have : orbit G x = orbit G y := orbit_eq_iff.2 h
    exact TopologicalSpace.NonemptyCompacts.ext this
  let j : orbitRel.Quotient G X → TopologicalSpace.NonemptyCompacts X := Quotient.lift o hinv
  -- `x ↦ G(x)` is continuous: `d(g x, g y)` is small for all `g` once `y` is near `x`.
  have hcont : Continuous o := by
    refine Metric.continuous_iff'.2 fun x ε hε => ?_
    let F : G × X → ℝ := fun p => dist (p.1 • x) (p.1 • p.2)
    have hF : Continuous F := by fun_prop
    have hsub : (univ : Set G) ×ˢ ({x} : Set X) ⊆ F ⁻¹' Iio (ε / 2) := by
      rintro ⟨g, y⟩ ⟨-, hy⟩
      obtain rfl : y = x := hy
      simp only [mem_preimage, mem_Iio, F, dist_self]
      linarith
    obtain ⟨u, v, -, hv, hsu, hxv, huv⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton (isOpen_Iio.preimage hF) hsub
    refine Filter.mem_of_superset (hv.mem_nhds (hxv rfl)) fun y hy => ?_
    have hle : ∀ g : G, dist (g • x) (g • y) < ε / 2 := fun g =>
      huv (mk_mem_prod (hsu (mem_univ g)) hy)
    change dist (o y) (o x) < ε
    rw [hdist]
    refine lt_of_le_of_lt
      (Metric.hausdorffDist_le_of_mem_dist (r := ε / 2) (by linarith) ?_ ?_) (by linarith)
    · rintro _ ⟨g, rfl⟩
      exact ⟨g • x, mem_orbit x g, by rw [dist_comm]; exact (hle g).le⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨g • y, mem_orbit y g, (hle g).le⟩
  have hj : Continuous j := continuous_quot_lift _ hcont
  have hemb : IsEmbedding j := by
    refine ⟨isInducing_iff_nhds.2 fun q => le_antisymm (hj.tendsto q).le_comap ?_, ?_⟩
    · induction q using Quotient.inductionOn with
      | h x =>
        intro U hU
        obtain ⟨U', hU'U, hU', hxU'⟩ := mem_nhds_iff.1 hU
        have hO : IsOpen (Quotient.mk (orbitRel G X) ⁻¹' U') := hU'.preimage continuous_quot_mk
        have hsub : orbit G x ⊆ Quotient.mk (orbitRel G X) ⁻¹' U' := by
          rintro _ ⟨g, rfl⟩
          change Quotient.mk (orbitRel G X) (g • x) ∈ U'
          rw [quotient_mk_orbitRel_smul]
          exact hxU'
        obtain ⟨δ, hδ, hδsub⟩ := (hcpt x).exists_thickening_subset_open hO hsub
        refine Filter.mem_comap.2 ⟨Metric.ball (j (Quotient.mk _ x)) δ,
          Metric.ball_mem_nhds _ hδ, fun q hq => hU'U ?_⟩
        induction q using Quotient.inductionOn with
        | h y =>
          have hq' : dist (o y) (o x) < δ := hq
          rw [hdist] at hq'
          have : y ∈ Metric.thickening δ (orbit G x) := by
            rw [Metric.mem_thickening_iff_infDist_lt ⟨x, mem_orbit_self x⟩]
            exact lt_of_le_of_lt (Metric.infDist_le_hausdorffDist_of_mem (mem_orbit_self y)
              (hfin y x)) hq'
          exact hδsub this
    · intro q q' h
      induction q using Quotient.inductionOn with
      | h x =>
        induction q' using Quotient.inductionOn with
        | h y =>
          have h' : o x = o y := h
          have : orbit G x = orbit G y :=
            congrArg (fun K : TopologicalSpace.NonemptyCompacts X => (K : Set X)) h'
          exact Quotient.sound (orbit_eq_iff.1 this)
  exact hemb.metrizableSpace

end TopComb
