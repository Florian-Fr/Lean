module

public import TopComb.Cech.Acyclic
public import TopComb.GCW.OrbitSpaceCW
public import TopComb.TransformationGroups.OrbitSpaceContractible.CellularIncidence

/-!
# The orbit space of a `G`-complex of a discrete group, with its cells

Let `K` be a relative `G`-complex `(C, D)` of a discrete group `G`. The orbit pair `(C/G, D/G)` is a
relative CW complex with one `n`-cell for every equivariant `n`-cell `G/H × Dⁿ` of `K`, whose
characteristic map is the projection of the characteristic map `Dⁿ → X`
(T. tom Dieck, *Transformation Groups*, II.1, `TopComb.RelGCWComplex.orbitRelCWComplex`). In
contrast to `TopComb.RelGCWComplex.orbitCW` the cells are those of the chosen presentation of `K`,
so the projection `C → C/G` carries characteristic maps to characteristic maps
(`TopComb.RelGCWComplex.full_ordMap`).

For an absolute `G`-complex of a discrete group the ordinary cells with their incidence numbers form
an `IncidenceSystem` on which `G` acts cellularly (`RelGCWComplex.isEquivariant_incidenceSystem`):
an element that fixes a cell fixes its closure pointwise, and hence all cells in its boundary. The
system of the orbits is the incidence system of the orbit space
(`RelGCWComplex.isExact_incidenceSystem_orbit_iff`).
-/

@[expose] public section

noncomputable section

open Set Topology Metric MulAction

namespace TopComb

open OrbitProjection

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

namespace RelGCWComplex

section Relative

variable {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

/-- The ordinary cell `(j, H_j)` of an equivariant cell `j`. -/
def baseCell (n : ℕ) (j : K.cell n) : K.OrdCell n := ⟨j, ((1 : G) : G ⧸ K.isotropy n j)⟩

/-- The characteristic map of a cell of the orbit space, as a partial equivalence. -/
def orbitCellMap (n : ℕ) (j : K.cell n) : PartialEquiv (Fin n → ℝ) (orbitRel.Quotient G X) :=
  (K.cells n).fullAttachment.ordPEquiv ⟨j, ((() : Unit) : Unit ⧸ (⊤ : Subgroup Unit))⟩

/-- The characteristic map of a cell of the orbit space is the projection of the characteristic map
of the equivariant cell. -/
theorem orbitCellMap_apply (n : ℕ) (j : K.cell n) (x : Fin n → ℝ) :
    K.orbitCellMap n j x = full G (K.ordMap n (K.baseCell n j) x) := by
  by_cases hx : x ∈ closedBall (0 : Fin n → ℝ) 1
  · refine ((K.cells n).fullAttachment.ordMap_of_mem _ hx).trans ?_
    exact (full_smul (1 : G) _).symm.trans
      (congrArg (full G) ((K.cells n).ordMap_of_mem (K.baseCell n j) hx).symm)
  · refine ((K.cells n).fullAttachment.ordMap_of_notMem _ hx).trans ?_
    exact (full_smul (1 : G) _).symm.trans
      (congrArg (full G) ((K.cells n).ordMap_of_notMem (K.baseCell n j) hx).symm)

/-- **The projection carries characteristic maps to characteristic maps**: the ordinary cell
`(j, gH_j)` lies over the cell `j` of the orbit space. -/
theorem full_ordMap (n : ℕ) (i : K.OrdCell n) (x : Fin n → ℝ) :
    full G (K.ordMap n i x) = K.orbitCellMap n i.1 x := by
  obtain ⟨j, q⟩ := i
  induction q using QuotientGroup.induction_on with | H g => ?_
  have h : (⟨j, (g : G ⧸ K.isotropy n j)⟩ : K.OrdCell n) =
      ⟨(K.baseCell n j).1, g • (K.baseCell n j).2⟩ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (g : G ⧸ K.isotropy n j) = ((g * 1 : G) : G ⧸ K.isotropy n j)
    rw [mul_one]
  rw [h]
  refine Eq.trans ?_ (K.orbitCellMap_apply n j x).symm
  exact (congrArg (full G) ((K.cells n).smul_ordMap g (K.baseCell n j) x).symm).trans
    (full_smul g _)

variable [DiscreteTopology G] [ContinuousSMul G X] [T2Space X]

/-- **The orbit pair of a `G`-complex of a discrete group as a CW complex**, with one `n`-cell for
every equivariant `n`-cell of `K` and the projected characteristic maps. -/
@[instance_reducible]
def orbitRelCWComplex {C' D' : Set (orbitRel.Quotient G X)} (hC : full G '' C = C')
    (hD : full G '' D = D') : RelCWComplex C' D' where
  cell n := K.cell n
  map n j := K.orbitCellMap n j
  source_eq _ _ := rfl
  continuousOn n j :=
    have : ContinuousSMul Unit (orbitRel.Quotient G X) := ⟨continuous_snd⟩
    (K.cells n).fullAttachment.continuousOn_ordMap _
  continuousOn_symm n j :=
    have : ContinuousSMul Unit (orbitRel.Quotient G X) := ⟨continuous_snd⟩
    (K.cells n).fullAttachment.continuousOn_ordPEquiv_symm
      (full_closed (fun g _ h => K.smul_mem_skeletonLT g h) (K.isClosed_skeletonLT n)) _
  pairwiseDisjoint' := by
    rintro ⟨n, j⟩ - ⟨m, j'⟩ - hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    dsimp only at hxx'
    rw [orbitCellMap_apply, orbitCellMap_apply] at hxx'
    obtain ⟨g, hg⟩ : ∃ g : G, g • K.ordMap n (K.baseCell n j) x = K.ordMap m (K.baseCell m j') x' :=
      Quotient.exact hxx'
    have h1 : K.ordMap m (K.baseCell m j') x' ∈ K.openCell m j' :=
      (K.cells m).ordMap_mem_openCell (K.baseCell m j') hx'
    have h2 : g • K.ordMap n (K.baseCell n j) x ∈ K.openCell n j := by
      rw [GCellAttachment.smul_ordMap]
      exact (K.cells n).ordMap_mem_openCell ⟨j, _⟩ hx
    rw [hg] at h2
    exact disjoint_left.1 (K.disjoint_openCell (j := j) (j' := j') hne) h2 h1
  disjointBase' n j := by
    subst hD
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ h
    rw [orbitCellMap_apply] at h
    have h' : K.ordMap n (K.baseCell n j) x ∈ full G ⁻¹' (full G '' D) := h
    rw [full_preimage fun g x hx => K.smul_mem_base g hx] at h'
    exact disjoint_left.1 (K.disjoint_openCell_base n j)
      ((K.cells n).ordMap_mem_openCell (K.baseCell n j) hx) h'
  mapsTo n j := by
    classical
    subst hD
    obtain ⟨I, hI⟩ := K.toRelCWComplex.mapsTo n (K.baseCell n j)
    refine ⟨fun m => (I m).image Sigma.fst, fun x hx => ?_⟩
    dsimp only
    rw [orbitCellMap_apply]
    rcases hI hx with h | h
    · exact .inl ⟨_, h, rfl⟩
    · obtain ⟨m, hm, i, hi, y, hy, hyx⟩ : ∃ m, ∃ _ : m < n, ∃ i ∈ I m, ∃ y ∈
          closedBall (0 : Fin m → ℝ) 1, K.ordMap m i y = K.ordMap n (K.baseCell n j) x := by
        obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
        obtain ⟨i, hi, y, hy, h⟩ := mem_iUnion₂.1 h
        exact ⟨m, hm, i, hi, y, hy, h⟩
      refine .inr (mem_iUnion₂.2 ⟨m, hm, mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, y, hy,
        ?_⟩⟩)
      rw [← full_ordMap, hyx]
  closed' A hAC := by
    subst hC hD
    rintro ⟨hcell, hbase⟩
    have hq : Continuous (full G : X → orbitRel.Quotient G X) := continuous_quotient_mk'
    refine ((isQuotientMap_iff_isClosed.1 (show IsQuotientMap (full G : X → _) from
      isQuotientMap_quotient_mk')).2 _).2 ?_
    refine K.toRelCWComplex.closed' _ ?_ ⟨fun n i => ?_, ?_⟩
    · have hb := preimage_mono (f := full G) hAC
      rwa [full_preimage fun g x hx => K.smul_mem g hx] at hb
    · have hcl : IsClosed (K.ordMap n i '' closedBall 0 1) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          ((K.cells n).continuousOn_ordMap i)).isClosed
      have : full G ⁻¹' A ∩ K.ordMap n i '' closedBall 0 1 =
          full G ⁻¹' (A ∩ K.orbitCellMap n i.1 '' closedBall 0 1) ∩
            K.ordMap n i '' closedBall 0 1 := by
        ext y
        constructor
        · rintro ⟨hy, x, hx, rfl⟩
          exact ⟨⟨hy, x, hx, (K.full_ordMap n i x).symm⟩, x, hx, rfl⟩
        · rintro ⟨⟨hy, -⟩, h⟩
          exact ⟨hy, h⟩
      exact this ▸ ((hcell n i.1).preimage hq).inter hcl
    · have h := hbase.preimage hq
      rwa [preimage_inter, full_preimage fun g x hx => K.smul_mem_base g hx] at h
  isClosedBase := hD ▸ full_closed (fun g _ h => K.smul_mem_base g h) K.isClosed_base
  union' := by
    subst hC hD
    refine Subset.antisymm (union_subset (image_mono K.base_subset)
      (iUnion₂_subset fun n j => ?_)) ?_
    · rintro _ ⟨x, -, rfl⟩
      rw [orbitCellMap_apply]
      exact ⟨_, K.skeletonLT_subset _ ((K.cells n).ordMap_mem _ x), rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases K.mem_iff.1 hy with h | ⟨n, j, g, z, hz, rfl⟩
      · exact .inl ⟨_, h, rfl⟩
      · refine .inr (mem_iUnion₂.2 ⟨n, j, z, z.2, ?_⟩)
        rw [full_smul, orbitCellMap_apply]
        congr 1
        exact ((K.cells n).ordMap_mk j 1 z).trans (one_smul _ _)

end Relative

section Absolute

variable {C : Set X} (K : RelGCWComplex.{0, 0} G C ∅) [DiscreteTopology G] [ContinuousSMul G X]
  [T2Space X]

/-- The augmented incidence system of the ordinary cells of a `G`-complex. -/
abbrev incidenceSystem : IncidenceSystem.{0} :=
  letI : CWComplex C := K.toRelCWComplex.toCWComplex
  cellularIncidenceSystem C

/-- The action of `G` on the cells of the augmented incidence system: trivial on the `0`-cell, and
`g • (j, qH_j) = (j, gqH_j)` on the ordinary cells. -/
instance incidenceSystemAction : ∀ n, MulAction G (K.incidenceSystem.cell n)
  | 0 => { smul := fun _ a => a, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  | n + 1 => inferInstanceAs (MulAction G (K.OrdCell n))

/-- **The action on the cells of a `G`-complex is cellular**: translations are compatible with the
incidence numbers, and an element that fixes a cell fixes every cell in its boundary. -/
theorem isEquivariant_incidenceSystem : K.incidenceSystem.IsEquivariant G where
  smul_boundary g n := by
    let : CWComplex C := K.toRelCWComplex.toCWComplex
    match n with
    | 0 => exact fun _ => (Finsupp.mapDomain_id (v := Finsupp.single () (1 : ℤ))).symm
    | n + 1 =>
      exact cellularBoundaryColumn_map (K.isCellular_smulHom g)
        (fun n (i : K.OrdCell n) => g • i) (fun n i x _ _ => (K.cells n).smul_ordMap g i x) n
  smul_eq_of_mem g n a ha b hb := by
    let : CWComplex C := K.toRelCWComplex.toCWComplex
    match n, a, ha, b, hb with
    | 0, _, _, _, _ => rfl
    | n + 1, a, ha, b, hb =>
      -- the attaching sphere of `a` meets the open cell `b`, and `g` fixes it pointwise
      change K.OrdCell n at b
      change K.OrdCell (n + 1) at a
      have h0 : (0 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_self one_pos
      obtain ⟨y, -, hy⟩ := exists_map_eq_of_mem_support (C := C) hb
        (x := K.ordMap n b 0) ⟨0, h0, rfl⟩
      change K.ordMap (n + 1) a y = K.ordMap n b 0 at hy
      have h1 : g • K.ordMap n b 0 = K.ordMap n b 0 := by
        rw [← hy]
        exact ((K.cells (n + 1)).smul_ordMap g a y).trans
          (congrArg (fun i => K.ordMap (n + 1) i y) ha)
      have h2 : g • K.ordMap n b 0 = K.ordMap n (g • b) 0 := (K.cells n).smul_ordMap g b 0
      exact ((K.cells n).ordMap_injOn h0 h0 (h2.symm.trans h1)).1

/-- A finite-dimensional `G`-complex has a bounded incidence system. -/
theorem isBounded_incidenceSystem {d : ℕ} (hd : K.skeletonLT d = C) :
    K.incidenceSystem.IsBounded := by
  refine ⟨d + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun a => ?_⟩
  change K.OrdCell n at a
  have h1 : K.ordMap n a 0 ∈ K.openCell n a.1 :=
    (K.cells n).ordMap_mem_openCell a (mem_ball_self one_pos)
  exact disjoint_left.1 (K.disjoint_openCell_skeletonLT (Nat.le_of_succ_le_succ hn) a.1) h1
    (hd.symm.subset (K.openCell_subset n a.1 h1))

section OrbitSpace

variable {C' : Set (orbitRel.Quotient G X)} (hC : full G '' C = C')
  [T2Space (orbitRel.Quotient G X)]

/-- The orbit space of a `G`-complex of a discrete group as a CW complex, with the cells of `K`. -/
@[instance_reducible]
def orbitCWComplex : CWComplex C' :=
  letI := K.orbitRelCWComplex (D' := ∅) hC (image_empty _)
  RelCWComplex.toCWComplex C'

/-- The projection `C → C/G`. -/
def orbitHom : TopCat.of C ⟶ TopCat.of C' :=
  TopCat.ofHom ⟨fun x => ⟨full G x.1, hC ▸ mem_image_of_mem _ x.2⟩,
    (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _⟩

theorem isCellular_orbitHom :
    letI : CWComplex C := K.toRelCWComplex.toCWComplex
    letI := K.orbitCWComplex hC
    TauCeti.IsCellular C C' (orbitHom hC) := by
  let : CWComplex C := K.toRelCWComplex.toCWComplex
  let := K.orbitCWComplex hC
  exact TauCeti.isCellular_of_map_eq _ _ (fun _ hx => hx.elim) fun n i =>
    ⟨i.1, fun x _ _ => K.full_ordMap n i x⟩

/-- The augmented incidence system of the orbit space. -/
abbrev orbitSpaceSystem : IncidenceSystem.{0} :=
  letI := K.orbitCWComplex hC
  cellularIncidenceSystem C'

/-- The projection `C → C/G` on the augmented incidence systems. -/
def orbitSystemHom : IncidenceSystem.Hom K.incidenceSystem (K.orbitSpaceSystem hC) :=
  letI : CWComplex C := K.toRelCWComplex.toCWComplex
  letI := K.orbitCWComplex hC
  cellularIncidenceSystemHom (K.isCellular_orbitHom hC) (fun _ i => i.1)
    fun n i x _ _ => K.full_ordMap n i x

/-- **The incidence system of the orbit space is the system of the orbits of cells**; hence the
exactness of the two complexes is equivalent. -/
theorem isExact_incidenceSystem_orbit_iff (R : Type*) [CommRing R] :
    (K.incidenceSystem.orbit K.isEquivariant_incidenceSystem).IsExact R ↔
      (K.orbitSpaceSystem hC).IsExact R := by
  refine IncidenceSystem.isExact_orbit_iff_of_hom _ (K.orbitSystemHom hC) (fun n => ?_)
    fun n a b => ?_
  · match n with
    | 0 => exact Function.surjective_id
    | n + 1 => exact fun j => ⟨K.baseCell n j, rfl⟩
  · match n, a, b with
    | 0, _, _ => exact iff_of_true rfl ⟨1, rfl⟩
    | n + 1, a, b =>
      change K.OrdCell n at a b
      change a.1 = b.1 ↔ ∃ g : G, (⟨b.1, g • b.2⟩ : K.OrdCell n) = a
      refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ rfl⟩
      obtain ⟨i, p⟩ := a
      obtain ⟨j, q⟩ := b
      obtain rfl : i = j := h
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G q p
      exact ⟨g, by rw [hg]⟩

end OrbitSpace

end Absolute

end RelGCWComplex

end TopComb
